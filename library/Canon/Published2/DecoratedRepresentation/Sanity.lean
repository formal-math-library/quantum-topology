/-
Tests for decorated representations.
-/
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.Links2.Penner.PlaneVectors
import Canon.Published2.DecoratedRepresentation
import Canon.Published2.Penner.Horocycle
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Tests for decorated representations

The sphere with three punctures has a decorated representation whose lambda lengths at the edges of
the Farey triangulation are `1` and `-1`.  The lambda lengths of any decorated representation are
invariant under the group up to sign and satisfy the Ptolemy relation; an element that fixes a cusp
has the trace `2` or `-2`.  Over the real numbers the vectors are horocycles, and the lambda length
is the exponential of half the signed distance between them.
-/

namespace Published2.DecoratedRepresentationSanity

open DecoratedRepresentation Matrix
open scoped MatrixGroups

variable {Γ C K : Type*} [Group Γ] [MulAction Γ C] [Field K]

/-- The lambda lengths of an arc of the surface, at two of its lifts, agree up to sign. -/
theorem lambdaLength_smul_smul (D : DecoratedRepresentation Γ C K) (γ : Γ) (c d : C) :
    D.lambdaLength (γ • c) (γ • d) = D.lambdaLength c d ∨
      D.lambdaLength (γ • c) (γ • d) = -D.lambdaLength c d := by
  have h : ∀ ε δ : K,
      (∀ i, D.vector (γ • c) i = ε * ((D.rep γ : Matrix (Fin 2) (Fin 2) K) *ᵥ D.vector c) i) →
      (∀ i, D.vector (γ • d) i = δ * ((D.rep γ : Matrix (Fin 2) (Fin 2) K) *ᵥ D.vector d) i) →
      D.lambdaLength (γ • c) (γ • d) = ε * δ * D.lambdaLength c d := by
    intro ε δ hε hδ
    have h1 := Penner.det_mulVec_mulVec (D.rep γ) (D.vector c) (D.vector d)
    simp only [lambdaLength, det_fin_two, of_apply, cons_val_zero, cons_val_one] at h1 ⊢
    rw [hε, hε, hδ, hδ]
    linear_combination ε * δ * h1
  rcases D.vector_smul γ c with hc | hc <;> rcases D.vector_smul γ d with hd | hd
  · exact .inl (by rw [h 1 1 (by simp [hc]) (by simp [hd]), one_mul, one_mul])
  · exact .inr (by rw [h 1 (-1) (by simp [hc]) (by simp [hd]), one_mul, neg_one_mul])
  · exact .inr (by rw [h (-1) 1 (by simp [hc]) (by simp [hd]), mul_one, neg_one_mul])
  · exact .inl (by rw [h (-1) (-1) (by simp [hc]) (by simp [hd]), neg_one_mul, neg_neg, one_mul])

/-- The Ptolemy relation between the sides and the diagonals of a quadrilateral. -/
theorem ptolemy (D : DecoratedRepresentation Γ C K) (a b c d : C) :
    D.lambdaLength a c * D.lambdaLength b d =
      D.lambdaLength a b * D.lambdaLength c d + D.lambdaLength a d * D.lambdaLength b c := by
  simp only [lambdaLength, det_fin_two, of_apply, cons_val_zero, cons_val_one]
  ring

/-- The monodromy round a puncture has the trace `2` or `-2`. -/
theorem trace_of_smul_eq (D : DecoratedRepresentation Γ C K) {γ : Γ} {c : C} (h : γ • c = c) :
    (D.rep γ).1.trace = 2 ∨ (D.rep γ).1.trace = -2 := by
  have key : ∀ ε : K, ε * ε = 1 →
      (∀ i, ((D.rep γ : Matrix (Fin 2) (Fin 2) K) *ᵥ D.vector c) i = ε * D.vector c i) →
      (D.rep γ).1.trace = 2 * ε := by
    intro ε hε hv
    have h0 := hv 0
    have h1 := hv 1
    have hdet := (D.rep γ).det_coe
    rw [mulVec_fin_two] at h0 h1
    rw [det_fin_two] at hdet
    simp only [cons_val_zero, cons_val_one] at h0 h1
    rw [trace_fin_two]
    have h2 : ∀ i, (2 * ε - ((D.rep γ).1 0 0 + (D.rep γ).1 1 1)) * ε * D.vector c i = 0 := by
      intro i
      fin_cases i
      · show _ * D.vector c 0 = 0
        linear_combination ((D.rep γ).1 1 1 - ε) * h0 - (D.rep γ).1 0 1 * h1 -
          D.vector c 0 * hdet + D.vector c 0 * hε
      · show _ * D.vector c 1 = 0
        linear_combination ((D.rep γ).1 0 0 - ε) * h1 - (D.rep γ).1 1 0 * h0 -
          D.vector c 1 * hdet + D.vector c 1 * hε
    by_contra hne
    refine D.vector_ne_zero c (funext fun i => ?_)
    have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
    exact (mul_eq_zero.1 (h2 i)).resolve_left
      (mul_ne_zero (fun h3 => hne (sub_eq_zero.1 h3).symm) hε0)
  have hs := D.vector_smul γ c
  rw [h] at hs
  rcases hs with hs | hs
  · exact .inl ((key 1 (one_mul 1) fun i => by rw [← hs, one_mul]).trans (mul_one 2))
  · refine .inr ((key (-1) (by ring) fun i => ?_).trans (by ring))
    rw [neg_one_mul, ← Pi.neg_apply, ← neg_eq_iff_eq_neg.2 hs]

/-- The vectors at the ends of an edge are independent when its lambda length is not zero. -/
theorem isGeneric_iff (D : DecoratedRepresentation Γ C K) (e : Set (Sym2 C)) :
    D.IsGeneric e ↔ ∀ c d, s(c, d) ∈ e → D.lambdaLength c d ≠ 0 := by
  refine forall₃_congr fun c d _ => ?_
  rw [lambdaLength, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_rows_iff_isUnit]
  rfl

/-- The trivial representation with one vector at all cusps is decorated.  Its lambda lengths
vanish, and it is generic for no triangulation. -/
theorem exists_forall_not_isGeneric (Γ C K : Type*) [Group Γ] [MulAction Γ C] [Field K] :
    ∃ D : DecoratedRepresentation Γ C K, D.rep = 1 ∧ (∀ c, D.vector c = ![1, 0]) ∧
      ∀ c d, D.lambdaLength c d = 0 ∧ ¬ D.IsGeneric {s(c, d)} := by
  have h : ∀ c d, (⟨1, fun _ => ![1, 0], fun _ h => one_ne_zero (congrFun h 0),
      fun _ _ => .inl (one_mulVec _).symm⟩ : DecoratedRepresentation Γ C K).lambdaLength c d = 0 :=
    fun c d => by simp [lambdaLength, det_fin_two]
  exact ⟨_, rfl, fun _ => rfl, fun c d =>
    ⟨h c d, fun hD => (isGeneric_iff _ _).1 hD c d rfl (h c d)⟩⟩

/-! ### The sphere with three punctures -/

open FareySet Modular in
/-- **The Farey decoration.**  The group of the sphere with three punctures is a group of integral
matrices, and the vector of the cusp `p / q` is `(p, q)`.  The lambda lengths are `1` or `-1` at the
edges of the Farey triangulation, and `q` at the geodesic from `∞` to `p / q`. -/
theorem exists_thricePuncturedSphere (K : Type*) [Field K] :
    ∃ D : DecoratedRepresentation sanov Cusp K,
      (∀ g i j, (D.rep g).1 i j = (g.1.1 i j : K)) ∧
      (∀ c d, thricePuncturedSphere.IsEdge s(c, d) →
        D.lambdaLength c d = 1 ∨ D.lambdaLength c d = -1) ∧
      (∀ r : ℚ, D.lambdaLength infty (ofRat r) = r.den) ∧
      D.IsGeneric {s | thricePuncturedSphere.IsEdge s} := by
  let D : DecoratedRepresentation sanov Cusp K :=
    { rep := (SpecialLinearGroup.map (Int.castRingHom K)).comp sanov.subtype
      vector := fun x => ![((vec x).1 : K), ((vec x).2 : K)]
      vector_ne_zero := fun x h => by
        obtain ⟨a, b, hab⟩ := isCoprime_vec x
        have h0 : ((vec x).1 : K) = 0 := congrFun h 0
        have h1 : ((vec x).2 : K) = 0 := congrFun h 1
        have h2 := congrArg (Int.cast (R := K)) hab
        push_cast at h2
        rw [h0, h1] at h2
        simp at h2
      vector_smul := fun g x => by
        have h : ∀ y : ℤ × ℤ, ((SpecialLinearGroup.map (Int.castRingHom K)) g.1).1.mulVec
            ![(y.1 : K), (y.2 : K)] = ![((act g y).1 : K), ((act g y).2 : K)] := by
          intro y
          rw [mulVec_fin_two]
          simp [act]
        refine (vec_smul g.1 x).imp (fun h1 => ?_) fun h1 => ?_
        · rw [Subgroup.smul_def, h1]
          exact (h _).symm
        · rw [Subgroup.smul_def, h1]
          refine Eq.trans ?_ (congrArg Neg.neg (h _)).symm
          simp }
  have hdet : ∀ c d, D.lambdaLength c d = (Modular.det (vec c) (vec d) : ℤ) := fun c d => by
    simp only [lambdaLength, det_fin_two, of_apply, cons_val_zero, cons_val_one, D, Modular.det]
    push_cast
    ring
  have hedge : ∀ c d, thricePuncturedSphere.IsEdge s(c, d) →
      D.lambdaLength c d = 1 ∨ D.lambdaLength c d = -1 := fun c d h => by
    have h1 : |Modular.det (vec c) (vec d)| = 1 := sphereLabel_isSome.1 h
    rw [hdet]
    rcases (abs_eq zero_le_one).1 h1 with h2 | h2 <;> simp [h2]
  refine ⟨D, fun g i j => rfl, hedge, fun r => ?_, ?_⟩
  · rw [hdet, vec_infty, vec_ofRat, Modular.det]
    simp
  · rw [isGeneric_iff]
    intro c d h
    rcases hedge c d h with h1 | h1 <;> rw [h1] <;> simp

/-! ### Horocycles -/

open UpperHalfPlane in
/-- Isometries of the upper half-plane preserve the pairing of points with the vectors of
horocycles. -/
private theorem conePairing_smul (g : SL(2, ℝ)) (v : Fin 2 → ℝ) (z : ℍ) :
    Penner.conePairing ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (g • z) = Penner.conePairing v z := by
  have h0 : denom (g : GL (Fin 2) ℝ) z ≠ 0 := denom_ne_zero _ z
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rw [det_fin_two] at h
    exact_mod_cast h
  have h1 : (((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 0 : ℂ) -
      ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) 1 * ((g • z : ℍ) : ℂ) =
      (v 0 - v 1 * z) / denom (g : GL (Fin 2) ℝ) z := by
    have h2 : ((g • z : ℍ) : ℂ) * denom (g : GL (Fin 2) ℝ) z = g 0 0 * z + g 0 1 := by
      rw [coe_specialLinearGroup_apply]
      exact div_mul_cancel₀ _ h0
    have h3 : denom (g : GL (Fin 2) ℝ) z = g 1 0 * z + g 1 1 := rfl
    rw [eq_div_iff h0, sub_mul, mul_assoc, h2, h3, mulVec_fin_two]
    push_cast [cons_val_zero, cons_val_one]
    linear_combination (v 0 - v 1 * z : ℂ) * hdet
  have h4 : (g • z).im = z.im / Complex.normSq (denom (g : GL (Fin 2) ℝ) z) := by
    have h5 := im_smul_eq_div_normSq (g : GL (Fin 2) ℝ) z
    rw [SpecialLinearGroup.coeToGL_det, Units.val_one, abs_one, one_mul] at h5
    exact h5
  rw [Penner.conePairing, h1, h4, map_div₀, div_div_div_cancel_right₀ (Complex.normSq_pos.2 h0).ne']
  rfl

open UpperHalfPlane in
/-- **Penner's lambda length.**  Over the real numbers the vectors at two cusps are horocycles.
Along the geodesic from the first to the second, the horoball of the first ends at the time `0` and
that of the second begins at the time `δ` for which the lambda length is `exp (δ / 2)` up to sign.
-/
theorem exists_geodesic {Γ C : Type*} [Group Γ] [MulAction Γ C]
    (D : DecoratedRepresentation Γ C ℝ) {c d : C} (h : D.lambdaLength c d ≠ 0) :
    ∃ (γ : ℝ → ℍ) (δ : ℝ), Isometry γ ∧ (∀ t, γ t ∈ Penner.horoball (D.vector c) ↔ t < 0) ∧
      (∀ t, γ t ∈ Penner.horoball (D.vector d) ↔ δ < t) ∧
      |D.lambdaLength c d| = Real.exp (δ / 2) := by
  obtain ⟨g, hg⟩ := Penner.exists_mulVec_one_zero_eq (D.vector_ne_zero c)
  obtain ⟨u, hu⟩ := Penner.exists_mulVec_eq g (D.vector d)
  have hl : D.lambdaLength c d = u 1 := by
    rw [lambdaLength, ← hg, ← hu, Penner.det_mulVec_mulVec, det_fin_two]
    simp
  rw [hl] at h ⊢
  obtain ⟨n, hn0, hn1⟩ : ∃ n : SL(2, ℝ), (n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = ![1, 0] ∧
      (n : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, u 1] = u := by
    refine ⟨⟨!![1, u 0 / u 1; 0, 1], by simp [det_fin_two]⟩, ?_, funext fun i => ?_⟩
    · rw [mulVec_fin_two]
      simp
    · rw [mulVec_fin_two]
      fin_cases i <;> simp [h]
  have hg' : ((g * n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 0] = D.vector c :=
    (mulVec_mulVec _ _ _).symm.trans ((congrArg _ hn0).trans hg)
  have hu' : ((g * n : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![0, u 1] = D.vector d :=
    (mulVec_mulVec _ _ _).symm.trans ((congrArg _ hn1).trans hu)
  refine ⟨fun t => (g * n) • ⟨⟨0, Real.exp (-t)⟩, Real.exp_pos _⟩, 2 * Real.log |u 1|, ?_,
    fun t => ?_, fun t => ?_, ?_⟩
  · exact (isometry_smul ℍ (g * n)).comp
      ((isometry_vertical_line 0).comp (IsometryEquiv.neg ℝ).isometry)
  · rw [← hg']
    refine Iff.trans (iff_of_eq (congrArg (· < 1) (conePairing_smul _ _ _))) ?_
    have h1 : Penner.conePairing ![1, 0] ⟨⟨0, Real.exp (-t)⟩, Real.exp_pos _⟩ = Real.exp t := by
      simp [Penner.conePairing, UpperHalfPlane.im, Real.exp_neg]
    rw [h1, Real.exp_lt_one_iff]
  · rw [← hu']
    refine Iff.trans (iff_of_eq (congrArg (· < 1) (conePairing_smul _ _ _))) ?_
    have h1 : Penner.conePairing ![0, u 1] ⟨⟨0, Real.exp (-t)⟩, Real.exp_pos _⟩ =
        Real.exp (2 * Real.log |u 1| - t) := by
      rw [Real.exp_sub, mul_comm, Real.exp_mul, Real.exp_log (abs_pos.2 h), Real.rpow_two, sq_abs]
      simp [Penner.conePairing, UpperHalfPlane.im, Real.exp_neg, Complex.normSq_apply]
      field_simp
    rw [h1, Real.exp_lt_one_iff, sub_neg]
  · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2 h)]

end Published2.DecoratedRepresentationSanity
