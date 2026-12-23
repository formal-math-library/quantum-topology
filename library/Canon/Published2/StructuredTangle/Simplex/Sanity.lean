import Canon.Lemmas.Bordism.Higher.Box
import Canon.Published2.StructuredTangle.Simplex
import Canon.Tangle.Higher.Point

/-!
# Tests for families of tangles with a tangential structure

*Dimensions.*  The members of a family are `n`-dimensional submanifolds of `ℝ^r × ℝ^(e+n)`, and the
lift of a point lies over its normal plane.

*Labels.*  The constant family of the point of `ℝ^r × ℝ^e`, spread out in the other directions, may
be labelled over the parameter `s` by any point `p s` of `P` over the plane `ℝ^r × ℝ^e × 0`, as long
as `p` is continuous: labels move along paths and do not jump.

*Extreme cases.*  The empty tangle has a structure for every `P`, and for the empty space `P` it is
the only tangle with a structure.
-/

namespace Published2.StructuredTangle

namespace SimplexSanity

open HigherBord HigherTangle Module

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ} {P : Type} [TopologicalSpace P]
  {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- The lift of a point lies over the normal plane at the point. -/
theorem toSubmodule_lift (σ : Simplex θ k l) (s : ExtSimplex l) (x : fibre σ.M s) :
    (θ ((σ.struct s).lift x)).toSubmodule =
      (tangentSpace (fibre σ.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))ᗮ := by
  rw [(σ.struct s).lift_gauss x, StableFraming.gaussPlane_self]

/-- The members of a family are `n`-dimensional: so are their tangent spaces. -/
theorem finrank_tangentSpace (σ : Simplex θ k l) (s : ExtSimplex l) (x : fibre σ.M s) :
    finrank ℝ (tangentSpace (fibre σ.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) = n := by
  have h := Submodule.finrank_add_finrank_orthogonal
    (tangentSpace (fibre σ.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))
  have hc : finrank ℝ (θ ((σ.struct s).lift x)).toSubmodule = r + e := (θ ((σ.struct s).lift x)).2.2
  rw [toSubmodule_lift σ s x] at hc
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = r + (e + n) := by simp
  omega

/-- The empty tangle has a structure for every space `P`, with all intervals. -/
theorem exists_M_eq_empty
    (θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l) :
    ∃ σ : Simplex θ k l, σ.I = I ∧ σ.M = ∅ :=
  ⟨{ toPBordSimplex := PBordSimplex.empty r n I
     struct _ := ⟨fun _ h => h.elim, ⟨fun x => x.2.elim, continuous_of_const fun x => x.2.elim⟩,
      fun x => x.2.elim⟩
     continuous_struct := continuous_of_const fun x => x.2.elim }, rfl, rfl⟩

/-- Only the empty tangles have a structure with values in the empty space. -/
theorem M_eq_empty_of_isEmpty [IsEmpty P] (σ : Simplex θ k l) : σ.M = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx => isEmptyElim ((σ.struct x.2.2).lift
    ⟨WithLp.toLp 2 (Sum.elim x.1 x.2.1), hx⟩)

/-- The constant family of the point of `ℝ^r × ℝ^e`, spread out to an open cube and with the label
`p s` over the parameter `s`, is a family of tangles with a structure exactly when `p` is
continuous. -/
theorem exists_lift_eq_iff {r e n l : ℕ} {P : Type} [TopologicalSpace P]
    (θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))
    (p : ExtSimplex l → P) (hp : ∀ s, θ (p s) = basePoint r e n) :
    (∃ σ : Simplex θ (fun _ => 1) l,
      σ.toPBordSimplex = (TangSimplex.point r e n (fun _ => 1) l).toPBordSimplex ∧
        ∀ s x, (σ.struct s).lift x = p s) ↔ Continuous p := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hm : ∀ s, (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M s := fun s => by
      rw [hσ]
      refine ⟨rfl, fun _ => rfl, fun i => ?_⟩
      norm_num [standardIntervals]
    exact (σ.continuous_struct.comp
      ((continuous_const.prodMk continuous_id).subtype_mk hm)).congr fun s => h s _
  · intro hc
    refine ⟨{ toPBordSimplex := (TangSimplex.point r e n (fun _ => 1) l).toPBordSimplex
              struct s := ⟨((TangSimplex.point r e n (fun _ => 1) l).framing s).isSubmanifold,
                ContinuousMap.const _ (p s), fun x => ?_⟩
              continuous_struct := hc.comp (continuous_snd.comp continuous_subtype_val) },
      rfl, fun _ _ => rfl⟩
    exact (congrArg RealGrassmannian.toSubmodule (hp s)).trans
      (((TangSimplex.point r e n (fun _ => 1) l).framing s).map_zero x)

end SimplexSanity

end Published2.StructuredTangle
