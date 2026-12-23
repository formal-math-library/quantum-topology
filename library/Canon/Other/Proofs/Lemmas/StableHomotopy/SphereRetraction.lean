import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereSection
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinSection

/-!
# Milnor's space of the sphere's group over that of the first coordinates

The cosets in the extended group of `T` of the elements of sign one of `S` are two spheres, when
`T` has one coordinate more. A partition of unity on the sphere
and continuous sections over hemispheres give a map of Milnor spaces compatible with them.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix Topology Set
open scoped unitInterval

namespace StableSymmetryType

namespace Splitting

variable {P : StableSymmetryType} {s a : ℕ} {hs : Disjoint {s} (auxiliary a)}
  (τ : P.Splitting s a hs) {S T : Finset ℕ}

include τ

/-- Milnor's space of the extended group of `T` maps to that of a set `S` with one coordinate less,
compatibly with the elements of sign one of `S`. -/
theorem exists_retraction (hS : Disjoint S (auxiliary a)) (hT : Disjoint T (auxiliary a))
    (hsS : s ∈ S) (h : S ⊆ T) (c : T) (hc : ∀ x : T, (x : ℕ) ∉ S ↔ x = c) :
    ∃ r : C(UniversalSpace (P.extended T a), UniversalSpace (P.extended S a)),
      ∀ k ∈ (P.sign S a).ker, ∀ x, r (P.extendedMap a h k • x) = k • r x := by
  let K := P.extended T a
  let incl := P.extendedMap a h
  have hincl : IsEmbedding incl := by
    refine ((P.continuous_extendedMap a _).isClosedEmbedding fun x y e => ?_).isEmbedding
    exact Subtype.ext (Prod.ext (congrArg (fun z : K => z.1.1) e)
      (P.incl_injective _ (congrArg (fun z : K => z.1.2) e)))
  have hρc : Continuous fun k : K => (P.extendedRho _ a hT k).1 :=
    continuous_subtype_val.comp (P.continuous_extendedRho _ a hT)
  obtain ⟨sec, hsec, hsec'⟩ := P.exists_hemisphere_section hT c
  let sgn : Bool → ℝ := fun b => if b then 1 else -1
  have hturn : ∀ p : T × Bool, ∃ g : K, P.sign _ a g = 1 ∧
      ∀ y, (P.extendedRho _ a hT g).1 c y = if p.1 = y then sgn p.2 else 0 := fun ⟨e, b⟩ => by
    obtain ⟨g, hg⟩ := P.exists_pullback_row_of_ne (a := c) (b := ⟨s, h hsS⟩)
      (fun e' => ((hc ⟨s, h hsS⟩).2 e'.symm) hsS) (fun y => if e = y then sgn b else 0)
      (by cases b <;> simp [sgn])
    refine ⟨P.toExtended _ a hT g, rfl, fun y => ?_⟩
    rw [P.coe_extendedRho_toExtended]
    exact hg y
  choose turn hturn₁ hturn₂ using hturn
  let fix : K → K := fun k => k * τ.signHom (h hsS) (P.sign _ a k)
  let row : K → T → ℝ := fun k => (P.extendedRho _ a hT (fix k)).1 c
  have hfix : Continuous fix := continuous_id.mul
    ((continuous_of_discreteTopology (f := τ.signHom (h hsS) (S := T))).comp
      (continuous_fst.comp continuous_subtype_val))
  have hrow : Continuous row :=
    continuous_pi fun y => (continuous_apply_apply _ y).comp (hρc.comp hfix)
  have hfix₁ : ∀ k, P.sign _ a (fix k) = 1 := fun k => by
    simp only [fix, map_mul, τ.sign_signHom, Int.units_mul_self]
  have hunit : ∀ k, ∑ y, row k y ^ 2 = 1 := fun k => by
    have e := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff T ℝ).1
      (P.extendedRho _ a hT (fix k)).2) c) c
    simpa [Matrix.mul_apply, row, sq] using e
  let δ : ℝ := 1 / (Fintype.card T + 1)
  have hδ : 0 < δ := by positivity
  let bump : T × Bool → K → ℝ := fun p k => max (sgn p.2 * row k p.1 - δ) 0
  have htotal : ∀ k, 0 < ∑ p, bump p k := fun k => by
    by_contra h
    have h0 : ∀ p, bump p k = 0 := fun p =>
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ => le_max_right _ _).1
        (le_antisymm (not_lt.1 h) (Finset.sum_nonneg fun p _ => le_max_right _ _)) p
        (Finset.mem_univ p)
    have hle : ∀ c, row k c ^ 2 ≤ δ ^ 2 := fun c => by
      have h1 := max_eq_right_iff.1 (h0 (c, true))
      have h2 := max_eq_right_iff.1 (h0 (c, false))
      simp [sgn] at h1 h2
      exact sq_le_sq' (by linarith) (by linarith)
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hle c
    rw [hunit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hmul : δ * (Fintype.card T + 1 : ℝ) = 1 :=
      one_div_mul_cancel (by positivity)
    have hc : (0 : ℝ) ≤ Fintype.card T := Nat.cast_nonneg _
    nlinarith
  let weight : T × Bool → K → I := fun p k => ⟨bump p k / ∑ b, bump b k,
    div_nonneg (le_max_right _ _) (htotal k).le, (div_le_one (htotal k)).2
      (Finset.single_le_sum (f := fun b => bump b k) (fun b _ => le_max_right _ _)
        (Finset.mem_univ p))⟩
  have hweight : ∀ p, Continuous (weight p) := fun p => by
    have hb : ∀ b, Continuous (bump b) := fun b =>
      ((continuous_const.mul ((continuous_apply _).comp hrow)).sub continuous_const).max
        continuous_const
    exact Continuous.subtype_mk
      ((hb p).div (continuous_finsetSum _ fun b _ => hb b) fun k => (htotal k).ne') _
  have hweight₁ : ∀ k, ∑ p, (weight p k : ℝ) = 1 := fun k => by
    simp only [weight]
    rw [← Finset.sum_div, div_self (htotal k).ne']
  let moved : T × Bool → K → T → ℝ := fun p k =>
    (P.extendedRho _ a hT (turn p)).1 *ᵥ row k
  let elt : T × Bool → K → K := fun p k =>
    fix k * (sec (moved p k) * turn p)⁻¹
  let C : T × Bool → Set K := fun p => {k | δ ≤ sgn p.2 * row k p.1}
  have hmoved : ∀ p, ∀ k ∈ C p, moved p k ∈
      {u : T → ℝ | ∑ y, u y ^ 2 = 1 ∧ 0 < u c} := fun p k hk => by
    refine ⟨?_, ?_⟩
    · have e : moved p k ⬝ᵥ moved p k = row k ⬝ᵥ row k := by
        simp only [moved]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' T ℝ).1
            (P.extendedRho _ a hT (turn p)).2, Matrix.one_mulVec]
      simp only [dotProduct, ← sq, hunit] at e
      exact e
    · simp only [moved, Matrix.mulVec, dotProduct, hturn₂, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact hδ.trans_le hk
  have helt : ∀ p, ∀ k ∈ C p, elt p k ∈ (P.normalDatum T a hT c).N := fun p k hk => by
    obtain ⟨h1, h2⟩ := hsec' _ (hmoved p k hk)
    refine ⟨by simp only [elt, map_mul, map_inv, hfix₁, h1, hturn₁ p, mul_one, inv_one],
      fun j => ?_⟩
    let B := P.extendedRho _ a hT (sec (moved p k) * turn p)
    have hB : ∀ y, row k y = B.1 c y := fun y => by
      have e : (moved p k ᵥ* (P.extendedRho _ a hT (turn p)).1) y =
          row k y := by
        simp only [moved]
        rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          (Matrix.mem_orthogonalGroup_iff' T ℝ).1
            (P.extendedRho _ a hT (turn p)).2, Matrix.one_mulVec]
      rw [← e]
      simp [B, Matrix.mul_apply, Matrix.vecMul, dotProduct, h2]
    have hinv := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff T ℝ).1 B.2)
      c) j
    simp only [elt, map_mul (P.extendedRho _ a hT) (fix k), map_inv,
      Submonoid.coe_mul, Matrix.mul_apply]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => congrArg (· * _) (hB y)) ?_
    simpa [Matrix.mul_apply, Matrix.one_apply, B] using hinv
  let back : K → P.extended S a := Function.invFun incl
  have hback : ∀ p, ∀ k ∈ C p, incl (back (elt p k)) = elt p k := fun p k hk =>
    Function.invFun_eq
      (let ⟨x, _, hx⟩ := P.exists_extendedMap_eq hT h (fun x => (hc x).1) _ (helt p k hk); ⟨x, hx⟩)
  have hbackc : ∀ p, ContinuousOn (fun k => back (elt p k)) (C p) := fun p => by
    refine hincl.continuousOn_iff.2 (ContinuousOn.congr ?_ fun k hk => hback p k hk)
    refine hfix.continuousOn.mul (ContinuousOn.inv (ContinuousOn.mul
      (hsec.comp ?_ (hmoved p)) continuousOn_const))
    exact (continuous_const.matrix_mulVec hrow).continuousOn
  let cone : T × Bool → I × K → Cone (P.extended S a) := fun p z =>
    if δ ≤ sgn p.2 * row z.2 p.1 then Cone.mk (z.1 * weight p z.2) (back (elt p z.2))
    else Cone.mk 0 1
  have hzero : ∀ p k, sgn p.2 * row k p.1 ≤ δ → weight p k = 0 := fun p k h =>
    Subtype.ext (by simp [weight, bump, max_eq_right (sub_nonpos.2 h)])
  have hcone : ∀ p, Continuous (cone p) := fun p => by
    refine continuous_if_le continuous_const
      (continuous_const.mul ((continuous_apply p.1).comp (hrow.comp continuous_snd))) ?_
      continuousOn_const fun z hz => ?_
    · refine Cone.continuous_mk.comp_continuousOn
        (ContinuousOn.prodMk (f := fun z : I × K => z.1 * weight p z.2) ?_
          ((hbackc p).comp continuous_snd.continuousOn fun z hz => hz))
      exact ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp ((hweight p).comp continuous_snd))).subtype_mk _
        |>.continuousOn
    · simp only [hzero p z.2 hz.ge, mul_zero]
      exact Cone.mk_zero _ _
  let ψ : T × Bool → C(Cone K, Cone (P.extended S a)) := fun p =>
    ⟨Quotient.lift (cone p) (fun z z' h => by
      rcases h with rfl | ⟨h, h'⟩
      · rfl
      · simp only [cone, h, h', zero_mul]
        split_ifs <;> exact Cone.mk_zero _ _), (hcone p).quotient_lift _⟩
  have hψ : ∀ z, ∑ p, (Cone.height (ψ p z) : ℝ) = Cone.height z := fun z => by
    induction z using Quotient.inductionOn with
    | _ z =>
      have e : ∀ p, (Cone.height (ψ p (Quotient.mk _ z)) : ℝ) = z.1 * weight p z.2 := fun p => by
        change (Cone.height (cone p z) : ℝ) = _
        simp only [cone]
        split_ifs with h
        · simp
        · simp [hzero p z.2 (not_le.1 h).le]
      simp only [e, ← Finset.mul_sum, hweight₁, mul_one]
      rfl
  let e := (Fintype.equivFin (T × Bool)).symm
  refine UniversalSpace.exists_map_of_cones (Fintype.card_pos_iff.2 ⟨(c, true)⟩)
    (fun j => ψ (e j)) (fun z => (e.sum_comp fun p => (Cone.height (ψ p z) : ℝ)).trans (hψ z))
    incl _ fun k hk j z => ?_
  induction z using Quotient.inductionOn with
  | _ z =>
    obtain ⟨t, g⟩ := z
    change cone (e j) (t, incl k * g) = Cone.map (k * ·) (cone (e j) (t, g))
    have hk₁ : P.sign _ a (incl k) = 1 := MonoidHom.mem_ker.1 hk
    have hf : fix (incl k * g) = incl k * fix g := by
      simp only [fix, map_mul, hk₁, one_mul, mul_assoc]
    have hr : row (incl k * g) = row g := funext fun y => by
      simp only [row, hf, map_mul, Submonoid.coe_mul, Matrix.mul_apply]
      simp [incl, extendedRho_extendedMap_row h hS hT ((hc c).2 rfl)]
    have hb : ∀ b, bump b (incl k * g) = bump b g := fun b => by simp only [bump, hr]
    have hw : weight (e j) (incl k * g) = weight (e j) g := Subtype.ext (by simp only [weight, hb])
    simp only [cone, hr, hw]
    split_ifs with h
    · rw [Cone.map_mk]
      refine congrArg (Cone.mk _) (hincl.injective ?_)
      have hm : moved (e j) (incl k * g) = moved (e j) g := by simp only [moved, hr]
      rw [map_mul, hback (e j) g h, hback (e j) (incl k * g) (by simpa [C, hr] using h)]
      simp only [elt, hf, hm, mul_assoc]
    · rw [Cone.map_mk]
      exact Cone.mk_zero _ _

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
