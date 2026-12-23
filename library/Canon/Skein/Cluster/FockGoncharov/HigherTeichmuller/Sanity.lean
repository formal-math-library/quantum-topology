import Canon.Skein.Cluster.FockGoncharov.HigherTeichmuller
import Canon.Skein.Teichmuller.Higher.Positive.Sanity
import Canon.Skein.Teichmuller.FockGoncharov.Surface

noncomputable section
open MulAction Matrix MulOpposite CategoryTheory HigherTeichmuller
open scoped MatrixGroups UpperHalfPlane

namespace HigherTeichmullerSanity

/-- The ray of the primitive vector `(a, b)`. -/
def ray (a b : ℤ) (h : Int.gcd a b = 1) : Farey.Ray := ⟨![a, b], h⟩

/-- The ray of the cusp `∞ = 1/0`. -/
def rInf : Farey.Ray := ray 1 0 (by norm_num)
/-- The ray of the cusp `0 = 0/1`. -/
def rZero : Farey.Ray := ray 0 1 (by norm_num)
/-- The ray of the cusp `1 = 1/1`. -/
def rOne : Farey.Ray := ray 1 1 (by norm_num)

/-- `(2, 0)` is not a ray: rays are primitive vectors. -/
theorem not_exists_ray_two_zero : ¬ ∃ r : Farey.Ray, r.1 = ![2, 0] := by
  rintro ⟨r, h⟩
  have := r.2
  rw [h] at this
  norm_num at this

/-- The ray of `∞` comes before the ray of `0`. -/
theorem det_rInf_rZero : rInf.det rZero = 1 := by
  norm_num [Farey.Ray.det, rInf, rZero, ray]

/-- The cusps `0, 1, ∞` get the marks `0, 1, 2`. -/
theorem fareyMark_zero_one_inf :
    rZero.fareyMark = 0 ∧ rOne.fareyMark = 1 ∧ rInf.fareyMark = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Farey.Ray.fareyMark, rZero, rOne, rInf, ray]

/-- Farey neighbours (`det = 1`) get distinct marks. -/
theorem fareyMark_ne_of_det_eq_one (r r' : Farey.Ray) (h : r.det r' = 1) :
    r.fareyMark ≠ r'.fareyMark := by
  have hp := congrArg (· % 2) h
  simp only [Farey.Ray.det] at hp
  rw [Int.sub_emod, Int.mul_emod, Int.mul_emod (r.1 1)] at hp
  unfold Farey.Ray.fareyMark
  rcases Int.emod_two_eq_zero_or_one (r.1 0) with ha | ha <;>
  rcases Int.emod_two_eq_zero_or_one (r.1 1) with hb | hb <;>
  rcases Int.emod_two_eq_zero_or_one (r'.1 0) with hc | hc <;>
  rcases Int.emod_two_eq_zero_or_one (r'.1 1) with hd | hd <;>
  simp only [ha, hb, hc, hd] at hp ⊢ <;> first | (norm_num at hp; done) | decide

/-- The Farey edge `(∞, 0)`. -/
def edgeInfZero : Farey.Edge :=
  Quot.mk _ ⟨(rInf, rZero), by norm_num [Farey.Ray.det, rInf, rZero, ray]⟩

/-- The edge `(0, ∞)` is labelled `1`: the mark of its opposite vertices `±1`. -/
theorem mark_edgeInfZero : edgeInfZero.mark = 1 := by
  show -(rInf.fareyMark + rZero.fareyMark) = 1
  rw [fareyMark_zero_one_inf.1, fareyMark_zero_one_inf.2.2]
  decide

/-- The label of a Farey edge differs from the marks of both its endpoints. -/
theorem mark_ne_fareyMark (e : {e : Farey.Ray × Farey.Ray // e.1.det e.2 = 1}) :
    Farey.Edge.mark (Quot.mk _ e) ≠ e.1.1.fareyMark ∧
      Farey.Edge.mark (Quot.mk _ e) ≠ e.1.2.fareyMark := by
  have hne := fareyMark_ne_of_det_eq_one _ _ e.2
  show -(e.1.1.fareyMark + e.1.2.fareyMark) ≠ _ ∧ -(e.1.1.fareyMark + e.1.2.fareyMark) ≠ _
  generalize e.1.1.fareyMark = a at hne ⊢
  generalize e.1.2.fareyMark = b at hne ⊢
  revert a b
  decide

/-- The imaginary imAxis `{re z = 0}`, the geodesic from `0` to `∞`. -/
def imAxis : Set ℍ := {z : ℍ | z.re = 0}

/-- The real part of `δ • z`. -/
theorem re_smul (δ : SL(2, ℤ)) (z : ℍ) :
    (δ • z).re = (((δ.1 0 0 : ℂ) * z + δ.1 0 1) / ((δ.1 1 0 : ℂ) * z + δ.1 1 1)).re := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  rfl

/-- The matrices of `SL(2, ℤ)` preserving the imaginary imAxis are `±1, ±S`. -/
theorem entries_of_mapsTo (δ : SL(2, ℤ)) (h : ∀ z ∈ imAxis, δ • z ∈ imAxis) :
    δ.1 1 0 = 0 ∧ δ.1 0 1 = 0 ∧ δ.1 0 0 = δ.1 1 1 ∧ (δ.1 0 0 = 1 ∨ δ.1 0 0 = -1) ∨
      δ.1 0 0 = 0 ∧ δ.1 1 1 = 0 ∧ δ.1 1 0 = -δ.1 0 1 ∧ (δ.1 0 1 = 1 ∨ δ.1 0 1 = -1) := by
  have hd := δ.2
  rw [det_fin_two] at hd
  set a := δ.1 0 0
  set b := δ.1 0 1
  set c := δ.1 1 0
  set d := δ.1 1 1
  have hN : ∀ t : ℝ, 0 < t → (d : ℝ) * d + t * t * ((c : ℝ) * c) ≠ 0 := by
    intro t ht
    rcases eq_or_ne c 0 with hc | hc
    · have hd0 : d ≠ 0 := by
        intro h0; rw [hc, h0] at hd; simp only [mul_zero, sub_self, zero_ne_one] at hd
      have : (0 : ℝ) < (d : ℝ) * d := mul_self_pos.2 (by exact_mod_cast hd0)
      simp only [hc, Int.cast_zero, mul_zero, add_zero]
      exact this.ne'
    · have : (0 : ℝ) < t * t * ((c : ℝ) * c) :=
        mul_pos (mul_pos ht ht) (mul_self_pos.2 (by exact_mod_cast hc))
      nlinarith [mul_self_nonneg (d : ℝ)]
  have key : ∀ t : ℝ, (ht : 0 < t) → (b : ℝ) * d + t * t * (a * c) = 0 := fun t ht => by
    have := h ⟨t * Complex.I, by simpa using ht⟩ (by show ((t : ℂ) * Complex.I).re = 0; simp)
    change UpperHalfPlane.re (δ • (⟨t * Complex.I, _⟩ : ℍ)) = 0 at this
    rw [re_smul] at this
    simp only [Fin.isValue, Complex.div_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      Complex.intCast_im, Complex.mul_im, add_zero, zero_mul, zero_add, Complex.normSq_apply,
      Complex.add_im] at this
    rw [← add_div, div_eq_zero_iff] at this
    change (b : ℝ) * d + a * t * (c * t) = 0 ∨ (d : ℝ) * d + c * t * (c * t) = 0 at this
    rcases this with h1 | h1
    · linear_combination h1
    · exact absurd (by linear_combination h1) (hN t ht)
  have h1 := key 1 one_pos
  have h2 := key 2 two_pos
  have hac : a * c = 0 := by
    exact_mod_cast (by linear_combination (h2 - h1) / 3 : (a : ℝ) * c = 0)
  have hbd : b * d = 0 := by
    exact_mod_cast (by linear_combination (4 * h1 - h2) / 3 : (b : ℝ) * d = 0)
  rcases mul_eq_zero.1 hac with ha | hc <;> rcases mul_eq_zero.1 hbd with hb | hd0
  · simp only [ha, zero_mul, hb, sub_self, zero_ne_one] at hd
  · right
    have hbc : b * c = -1 := by linear_combination -hd + d * ha
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hbc with hb1 | hb1 <;> rw [hb1] at hbc ⊢ <;>
      exact ⟨ha, hd0, by omega, by simp⟩
  · left
    have had : a * d = 1 := by linear_combination hd + b * hc
    rcases Int.eq_one_or_neg_one_of_mul_eq_one had with h1 | h1 <;> rw [h1] at had ⊢ <;>
      exact ⟨hc, hb, by omega, by simp⟩
  · simp only [hd0, mul_zero, hc, sub_self, zero_ne_one] at hd

/-- A lift of a Farey edge. -/
abbrev EdgeLift : Type := {e : Farey.Ray × Farey.Ray // e.1.det e.2 = 1}

/-- The matrix `(r₁ | r₂) ∈ SL(2, ℤ)` of a lift `(r₁, r₂)` of a Farey edge; it carries `∞, 0` to
the cusps of `r₁, r₂`. -/
def edgeMatrix (e : EdgeLift) : SL(2, ℤ) :=
  ⟨!![e.1.1.1 0, e.1.2.1 0; e.1.1.1 1, e.1.2.1 1], by
    have := e.2
    simp only [Farey.Ray.det] at this
    rw [det_fin_two_of]; linear_combination this⟩

/-- Negation of rays is negation of vectors. -/
theorem coe_neg (r : Farey.Ray) : ((-r : Farey.Ray) : Fin 2 → ℤ) = -(r : Fin 2 → ℤ) := rfl

/-- The rotation `(r₁, r₂) ↦ (r₂, -r₁)` of lifts of a Farey edge. -/
def EdgeLift.rot (e : EdgeLift) : EdgeLift :=
  ⟨(e.1.2, -e.1.1), by
    have := e.2
    simp only [Farey.Ray.det] at this ⊢
    change e.1.2.1 0 * -e.1.1.1 1 - e.1.2.1 1 * -e.1.1.1 0 = 1
    linear_combination this⟩

/-- Rotating a lift multiplies its matrix by `S`. -/
theorem edgeMatrix_rot (e : EdgeLift) : edgeMatrix e.rot = edgeMatrix e * ModularGroup.S := by
  apply Subtype.ext
  change _ = (edgeMatrix e).1 * ModularGroup.S.1
  rw [show ModularGroup.S.1 = !![0, -1; 1, 0] from ModularGroup.coe_S]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [edgeMatrix, Fin.isValue, EdgeLift.rot, coe_neg, Pi.neg_apply, Fin.zero_eta,
      Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, Int.reduceNeg,
      mul_apply, Fin.sum_univ_two, mul_zero, mul_one, zero_add, mul_neg, add_zero]

/-- `S : z ↦ -1/z` preserves the imaginary imAxis. -/
theorem S_image_axis : (ModularGroup.S • ·) '' imAxis = imAxis := by
  have hS : ∀ z : ℍ, (ModularGroup.S • z).re = 0 ↔ z.re = 0 := fun z => by
    rw [re_smul]
    simp only [Fin.isValue, ModularGroup.coe_S, Int.reduceNeg, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, Int.cast_zero, zero_mul, cons_val_one, Int.cast_neg, Int.cast_one, zero_add,
      one_mul, add_zero, Complex.div_re, Complex.neg_re, Complex.one_re, UpperHalfPlane.coe_re,
      neg_mul, Complex.normSq_apply, UpperHalfPlane.coe_im, Complex.neg_im, Complex.one_im,
      neg_zero, zero_div, div_eq_zero_iff, neg_eq_zero, or_iff_left_iff_imp]
    intro h
    nlinarith [z.im_pos, mul_self_nonneg z.re, mul_pos z.im_pos z.im_pos]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hS z).2 hz
  · intro hw
    refine ⟨ModularGroup.S⁻¹ • w, (hS _).1 ?_, smul_inv_smul _ _⟩
    rwa [smul_inv_smul]

/-- The geodesic of `ℍ` joining the endpoints of a Farey edge, an element of `fareyEdges`. -/
def edgeGeodesic : Farey.Edge → UpperHalfPlane.fareyEdges :=
  Quot.lift (fun e => ⟨(edgeMatrix e • ·) '' imAxis, edgeMatrix e, rfl⟩) fun e e' h => by
    obtain rfl : e' = EdgeLift.rot e := Subtype.ext h
    refine Subtype.ext ?_
    change (edgeMatrix e • ·) '' imAxis = (edgeMatrix (EdgeLift.rot e) • ·) '' imAxis
    rw [edgeMatrix_rot, ← S_image_axis, Set.image_image, S_image_axis]
    simp only [mul_smul]

/-- The `j`-th column of a matrix of `SL(2, ℤ)`, a primitive vector. -/
def col (γ : SL(2, ℤ)) (j : Fin 2) : Farey.Ray :=
  ⟨![γ.1 0 j, γ.1 1 j], by
    have := congrFun (congrFun (adjugate_mul γ.1) j) j
    rw [γ.2, one_smul, one_apply_eq, mul_apply, Fin.sum_univ_two] at this
    exact Int.isCoprime_iff_gcd_eq_one.1 ⟨_, _, this⟩⟩

/-- Every edge of `fareyEdges` is the geodesic of a `Farey.Edge`. -/
theorem edgeGeodesic_surjective : Function.Surjective edgeGeodesic := by
  rintro ⟨_, γ, rfl⟩
  have hd := γ.2
  rw [det_fin_two] at hd
  refine ⟨Quot.mk _ ⟨(col γ 0, col γ 1), by
    show γ.1 0 0 * γ.1 1 1 - γ.1 1 0 * γ.1 0 1 = 1
    linear_combination hd⟩, Subtype.ext ?_⟩
  change (edgeMatrix _ • ·) '' imAxis = _
  congr 2

/-- Distinct `Farey.Edge`s have distinct geodesics. -/
theorem edgeGeodesic_injective : Function.Injective edgeGeodesic := by
  intro E E' h
  induction E using Quot.ind with | mk e => ?_
  induction E' using Quot.ind with | mk e' => ?_
  have h' : (edgeMatrix e • ·) '' imAxis = (edgeMatrix e' • ·) '' imAxis := congrArg Subtype.val h
  set δ := (edgeMatrix e)⁻¹ * edgeMatrix e'
  have hδ : ∀ z ∈ imAxis, δ • z ∈ imAxis := fun z hz => by
    obtain ⟨w, hw, hwz⟩ : edgeMatrix e' • z ∈ (edgeMatrix e • ·) '' imAxis := h' ▸ ⟨z, hz, rfl⟩
    rw [mul_smul, ← hwz, inv_smul_smul]
    exact hw
  have hM : edgeMatrix e' = edgeMatrix e * δ := by rw [mul_inv_cancel_left]
  have hent : ∀ i j, (edgeMatrix e').1 i j =
      (edgeMatrix e).1 i 0 * δ.1 0 j + (edgeMatrix e).1 i 1 * δ.1 1 j := fun i j => by
    rw [hM]
    change ((edgeMatrix e).1 * δ.1) i j = _
    rw [mul_apply, Fin.sum_univ_two]
  have hQ : ∀ (k : ℕ) (e : EdgeLift),
      (Quot.mk _ e : Farey.Edge) = Quot.mk _ (EdgeLift.rot^[k] e) := by
    intro k e
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; exact Quot.sound rfl
  obtain ⟨⟨r₁, r₂⟩, he⟩ := e
  obtain ⟨⟨r₁', r₂'⟩, he'⟩ := e'
  have c1 : ∀ i, r₁'.1 i = r₁.1 i * δ.1 0 0 + r₂.1 i * δ.1 1 0 := fun i => by
    fin_cases i
    · exact hent 0 0
    · exact hent 1 0
  have c2 : ∀ i, r₂'.1 i = r₁.1 i * δ.1 0 1 + r₂.1 i * δ.1 1 1 := fun i => by
    fin_cases i
    · exact hent 0 1
    · exact hent 1 1
  rcases entries_of_mapsTo δ hδ with ⟨hc, hb, had, ha | ha⟩ | ⟨ha, hd, hcb, hb | hb⟩
  · refine (hQ 0 _).trans (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_))
      (Subtype.ext (funext fun i => ?_)))))
    · simp only [Function.iterate_zero, id, c1, ha, hc]; ring
    · simp only [Function.iterate_zero, id, c2, ← had, ha, hb]; ring
  · refine (hQ 2 _).trans (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_))
      (Subtype.ext (funext fun i => ?_)))))
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        EdgeLift.rot, coe_neg, Pi.neg_apply, c1, ha, hc]; ring
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        EdgeLift.rot, coe_neg, Pi.neg_apply, c2, ← had, ha, hb]; ring
  · refine (hQ 3 _).trans (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_))
      (Subtype.ext (funext fun i => ?_)))))
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        EdgeLift.rot, coe_neg, Pi.neg_apply, c1, ha, hcb, hb]; ring
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        EdgeLift.rot, coe_neg, Pi.neg_apply, c2, hb, hd]; ring
  · refine (hQ 1 _).trans (congrArg _ (Subtype.ext (Prod.ext (Subtype.ext (funext fun i => ?_))
      (Subtype.ext (funext fun i => ?_)))))
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        EdgeLift.rot, c1, ha, hcb, hb]; ring
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
        EdgeLift.rot, coe_neg, Pi.neg_apply, c2, hb, hd]; ring

/-- `Farey.Edge` agrees with the library's Farey edges `UpperHalfPlane.fareyEdges`: the endpoint
geodesic map is a bijection. -/
theorem edgeGeodesic_bijective : Function.Bijective edgeGeodesic :=
  ⟨edgeGeodesic_injective, edgeGeodesic_surjective⟩

/-- Penner's standard decoration `r ↦ r ∈ ℝ²`. -/
def stdDecoration : Farey.Ray → Fin 2 → ℝ := fun r i => (r.1 i : ℝ)

/-- The standard decoration is a map (47). -/
theorem stdDecoration_isDecorated : Farey.IsDecoratedMap stdDecoration := by
  refine ⟨fun r => funext fun i => ?_, fun r r' h => ?_⟩
  · show ((-r.1 i : ℤ) : ℝ) = -(r.1 i : ℝ)
    push_cast; rfl
  · have : (0 : ℝ) < ((r.det r' : ℤ) : ℝ) := by exact_mod_cast h
    simpa only [Farey.Ray.det, stdDecoration, Int.cast_sub, Int.cast_mul] using this

/-- All area coordinates of the standard decoration are `1` (Penner's λ-lengths of the Farey
tessellation). -/
theorem areaCoordinate_std (E : Farey.Edge) :
    Farey.areaCoordinate ⟨stdDecoration, stdDecoration_isDecorated⟩ E = 1 := by
  induction E using Quot.ind with
  | mk e =>
    obtain ⟨⟨r, r'⟩, h⟩ := e
    show |(r.1 0 : ℝ) * r'.1 1 - r.1 1 * r'.1 0| = 1
    have : ((r.1 0 * r'.1 1 - r.1 1 * r'.1 0 : ℤ) : ℝ) = 1 := by exact_mod_cast h
    push_cast at this
    rw [this, abs_one]

/-- Exchanging the coordinates reverses orientation: not a map (47). -/
theorem not_isDecorated_swap : ¬ Farey.IsDecoratedMap fun r => ![(r.1 1 : ℝ), r.1 0] := by
  intro h
  have := h.2 rInf rZero (by norm_num [Farey.Ray.det, rInf, rZero, ray])
  norm_num [rInf, rZero, ray] at this

/-- The vector of `ℚ²` of a ray. -/
def ratVec (r : Farey.Ray) : Fin 2 → ℚ := fun i => (r.1 i : ℚ)

/-- A ray is a nonzero vector of `ℚ²`. -/
theorem ratVec_ne_zero (r : Farey.Ray) : ratVec r ≠ 0 := fun h => by
  have h0 : r.1 0 = 0 := Int.cast_eq_zero.1 (congrFun h 0 : ((r.1 0 : ℤ) : ℚ) = 0)
  have h1 : r.1 1 = 0 := Int.cast_eq_zero.1 (congrFun h 1 : ((r.1 1 : ℤ) : ℚ) = 0)
  have := r.2
  rw [h0, h1] at this
  norm_num at this

/-- `toRationalRay r` is the ray of the vector of `r`. -/
theorem toRationalRay_eq (r : Farey.Ray) :
    r.toRationalRay = rayOfNeZero ℚ (ratVec r) (ratVec_ne_zero r) := rfl

/-- Two primitive vectors on one ray of `ℚ²` are equal. -/
theorem toRationalRay_injective : Function.Injective Farey.Ray.toRationalRay := by
  intro r r' h
  rw [toRationalRay_eq, toRationalRay_eq, ray_eq_iff] at h
  obtain ⟨c, hc, hcv⟩ := h.exists_pos_left (ratVec_ne_zero r) (ratVec_ne_zero r')
  obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.2 r.2
  have hq : (u : ℚ) * r.1 0 + w * r.1 1 = 1 := by exact_mod_cast huw
  have h0 : c * r.1 0 = r'.1 0 := congrFun hcv 0
  have h1 : c * r.1 1 = r'.1 1 := congrFun hcv 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℚ) = c :=
    ⟨u * r'.1 0 + w * r'.1 1, by push_cast; rw [← h0, ← h1]; linear_combination c * hq⟩
  have hr' : ∀ i, r'.1 i = k * r.1 i := fun i => by
    have : c * r.1 i = r'.1 i := congrFun hcv i
    rw [← hk] at this
    exact_mod_cast this.symm
  have hpos : 0 < k := by exact_mod_cast hk ▸ hc
  have hg : Int.gcd (k * r.1 0) (k * r.1 1) = 1 := by rw [← hr' 0, ← hr' 1]; exact r'.2
  rw [Int.gcd_mul_left, r.2, mul_one] at hg
  have hk1 : k = 1 := by have := Int.natAbs_of_nonneg hpos.le; omega
  exact Subtype.ext (funext fun i => by rw [hr' i, hk1, one_mul])

/-- Every ray of `ℚ²` contains a primitive vector of `ℤ²`. -/
theorem toRationalRay_surjective : Function.Surjective Farey.Ray.toRationalRay := by
  intro ρ
  obtain ⟨v, hv, rfl⟩ : ∃ v hv, rayOfNeZero ℚ v hv = ρ := ⟨_, _, Module.Ray.someVector_ray ρ⟩
  set z : Fin 2 → ℤ := ![(v 0).num * (v 1).den, (v 1).num * (v 0).den] with hz
  have hD : (0 : ℚ) < (v 0).den * (v 1).den := by positivity
  have hzq : ∀ i, (z i : ℚ) = ((v 0).den * (v 1).den : ℚ) * v i := fun i => by
    fin_cases i
    · simp only [hz, Fin.zero_eta, Fin.isValue, cons_val_zero, Int.cast_mul, Int.cast_natCast]
      rw [← Rat.mul_den_eq_num]; ring
    · simp only [hz, Fin.mk_one, Fin.isValue, cons_val_one, cons_val_fin_one, Int.cast_mul,
        Int.cast_natCast]
      rw [← Rat.mul_den_eq_num]; ring
  have hgpos : 0 < Int.gcd (z 0) (z 1) := Nat.pos_of_ne_zero fun h0 => hv (funext fun i => by
    have hzi : z i = 0 := by
      fin_cases i
      · exact (Int.gcd_eq_zero_iff.1 h0).1
      · exact (Int.gcd_eq_zero_iff.1 h0).2
    have := hzq i
    rw [hzi, Int.cast_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hD.ne')
  have hg : ((Int.gcd (z 0) (z 1) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hdvd : ∀ i, (Int.gcd (z 0) (z 1) : ℤ) ∣ z i := fun i => by
    fin_cases i
    · exact Int.gcd_dvd_left _ _
    · exact Int.gcd_dvd_right _ _
  refine ⟨⟨fun i => z i / Int.gcd (z 0) (z 1), Int.gcd_div_gcd_div_gcd hgpos⟩, ?_⟩
  rw [toRationalRay_eq, ray_eq_iff]
  have e : ratVec ⟨fun i => z i / Int.gcd (z 0) (z 1), Int.gcd_div_gcd_div_gcd hgpos⟩ =
      (((v 0).den * (v 1).den : ℚ) / ((Int.gcd (z 0) (z 1) : ℤ) : ℚ)) • v := by
    funext i
    simp only [ratVec, Pi.smul_apply, smul_eq_mul]
    rw [Int.cast_div (hdvd i) hg, hzq i]
    ring
  rw [e]
  exact SameRay.sameRay_pos_smul_left v (div_pos hD (by exact_mod_cast hgpos))

/-- `Farey.Ray.toRationalRay` is a bijection `S¹(ℚ) ≃ Module.Ray ℚ ℚ²`. -/
theorem toRationalRay_bijective : Function.Bijective Farey.Ray.toRationalRay :=
  ⟨toRationalRay_injective, toRationalRay_surjective⟩

/-- The identification of the two models of `S¹(ℚ)`. -/
def rayEquiv : Farey.Ray ≃ RationalRay := Equiv.ofBijective _ toRationalRay_bijective

/-- The identification commutes with the antipode `s`. -/
theorem toRationalRay_neg (r : Farey.Ray) : (-r).toRationalRay = -r.toRationalRay := by
  rw [toRationalRay_eq, toRationalRay_eq, neg_rayOfNeZero]
  congr 1

/-- The identification preserves the sign of `det`: for any vectors `v, w` of the rays of `r, r'`,
`det(v, w) > 0` iff `det(r, r') > 0` (and so, exchanging `r, r'`, `det(v, w) < 0` iff
`det(r, r') < 0`); so coherent lifts of `P¹(ℚ)` are the same in both models. -/
theorem toRationalRay_det_pos_iff (r r' : Farey.Ray) {v w : Fin 2 → ℚ} (hv : v ≠ 0) (hw : w ≠ 0)
    (ev : rayOfNeZero ℚ v hv = r.toRationalRay) (ew : rayOfNeZero ℚ w hw = r'.toRationalRay) :
    0 < v 0 * w 1 - v 1 * w 0 ↔ 0 < r.det r' := by
  rw [toRationalRay_eq] at ev ew
  obtain ⟨c, hc, rfl⟩ := ((ray_eq_iff _ _).mp ev.symm).exists_pos_left (ratVec_ne_zero r) hv
  obtain ⟨d, hd, rfl⟩ := ((ray_eq_iff _ _).mp ew.symm).exists_pos_left (ratVec_ne_zero r') hw
  have e : (c • ratVec r) 0 * (d • ratVec r') 1 - (c • ratVec r) 1 * (d • ratVec r') 0 =
      (c * d) * ((r.det r' : ℤ) : ℚ) := by
    simp only [Pi.smul_apply, smul_eq_mul, ratVec, Farey.Ray.det]; push_cast; ring
  rw [e, mul_pos_iff_of_pos_left (mul_pos hc hd)]
  exact Int.cast_pos

/-- `diag(2, 1/2)`. -/
def diagTwo : SL(2, ℝ) := HopfAlgebra.SLTwo.d2 2 two_ne_zero

/-- Rescaling a decoration changes the affine flag: `A(ℝ) = G/U`, not `G/B`. -/
theorem affineFlag_ne_rescale : PositiveSanity.flag 1 ≠ PositiveSanity.flag diagTwo := by
  rw [Ne, PositiveSanity.flag_eq_flag_iff]
  intro h
  have := congrFun h 0
  norm_num [HopfAlgebra.SLTwo.firstCol, diagTwo] at this

/-- A Bézout column for `v`: `det (v | bez v) = gcd`. -/
def bez (v : Fin 2 → ℤ) : Fin 2 → ℤ := ![-(Int.gcdB (v 0) (v 1)), Int.gcdA (v 0) (v 1)]

/-- `v` is in the upper half-plane or the positive `x`-axis. -/
def IsPosVec (v : Fin 2 → ℤ) : Prop := 0 < v 0 ∨ (v 0 = 0 ∧ 0 < v 1)

/-- `IsPosVec` is decidable. -/
instance (v : Fin 2 → ℤ) : Decidable (IsPosVec v) := by unfold IsPosVec; infer_instance

/-- An odd choice of Bézout column. -/
def col2 (v : Fin 2 → ℤ) : Fin 2 → ℤ := if IsPosVec v then bez v else -bez (-v)

/-- A ray is a nonzero vector. -/
theorem ray_ne_zero (r : Farey.Ray) : r.1 ≠ 0 := fun h => by
  have := r.2
  rw [h] at this
  norm_num at this

/-- The Bézout column is odd: `c(-r) = -c(r)`. -/
theorem col2_neg (r : Farey.Ray) : col2 (-r.1) = -col2 r.1 := by
  have hv := ray_ne_zero r
  have h01 : r.1 0 ≠ 0 ∨ r.1 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv (funext fun i => by
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, hc.1, hc.2, Pi.zero_apply])
  unfold col2
  by_cases h : IsPosVec r.1
  · have h' : ¬ IsPosVec (-r.1) := by
      simp only [IsPosVec, Pi.neg_apply] at h ⊢; omega
    rw [if_neg h', if_pos h, neg_neg]
  · have h' : IsPosVec (-r.1) := by
      simp only [IsPosVec, Pi.neg_apply] at h ⊢; omega
    rw [if_pos h', if_neg h, neg_neg]

/-- `det (r | c(r)) = 1`. -/
theorem det_col2 (r : Farey.Ray) : r.1 0 * col2 r.1 1 - col2 r.1 0 * r.1 1 = 1 := by
  unfold col2 bez
  split_ifs
  · have := Int.gcd_eq_gcd_ab (r.1 0) (r.1 1)
    rw [r.2] at this
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast at this
    linarith
  · have := Int.gcd_eq_gcd_ab (-r.1 0) (-r.1 1)
    rw [Int.neg_gcd, Int.gcd_neg, r.2] at this
    simp only [Pi.neg_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast at this
    linarith

/-- The lift `(r | c(r)) ∈ SL₂(ℝ)` of the standard decoration. -/
def stdLift (r : Farey.Ray) : SL(2, ℝ) :=
  ⟨!![(r.1 0 : ℝ), (col2 r.1 0 : ℝ); (r.1 1 : ℝ), (col2 r.1 1 : ℝ)], by
    rw [det_fin_two_of]; exact_mod_cast det_col2 r⟩

/-- The lift is twisted: `(−r | c(−r)) = s_G (r | c(r))`, `s_G = −1`. -/
theorem stdLift_neg (r : Farey.Ray) : stdLift (-r) = -1 * stdLift r := by
  rw [neg_one_mul]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_neg]
  have hc := col2_neg r
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stdLift, hc, coe_neg]

/-- The first column of the standard lift is the standard decoration. -/
theorem col_stdLift (r : Farey.Ray) : HopfAlgebra.SLTwo.firstCol (stdLift r) = stdDecoration r := by
  funext i; fin_cases i <;> rfl

/-- The first column of a product. -/
theorem col_mul (a b : SL(2, ℝ)) (i : Fin 2) :
    HopfAlgebra.SLTwo.firstCol (a * b) i =
      (a : Matrix (Fin 2) (Fin 2) ℝ) i 0 * HopfAlgebra.SLTwo.firstCol b 0 +
        (a : Matrix (Fin 2) (Fin 2) ℝ) i 1 * HopfAlgebra.SLTwo.firstCol b 1 := by
  simp [HopfAlgebra.SLTwo.firstCol, Matrix.SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]

/-- An `SL₂`-lift whose first columns form a map (47) is, read along `rayEquiv`, a positive twisted
map `S¹(ℚ) → A(ℝ)`. -/
theorem isPositiveTwistedMap_of_isDecorated (g : Farey.Ray → SL(2, ℝ))
    (hg : Farey.IsDecoratedMap fun r => HopfAlgebra.SLTwo.firstCol (g r)) :
    IsPositiveTwistedMap HopfAlgebra.SLTwo.pinning HopfAlgebra.SLTwo.opposite
      HopfAlgebra.SLTwo.isOpposite
      fun ρ => PositiveSanity.flag (g (rayEquiv.symm ρ)) := by
  refine (PositiveSanity.isPositiveTwistedMap_iff fun ρ => g (rayEquiv.symm ρ)).mpr
    ⟨fun ρ => ?_, fun ρ σ h => hg.2 _ _ ?_⟩
  · obtain ⟨r, rfl⟩ := rayEquiv.surjective ρ
    have hn : -rayEquiv r = rayEquiv (-r) := (toRationalRay_neg r).symm
    rw [hn, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hg.1 r
  · exact (toRationalRay_det_pos_iff _ _ ρ.someVector_ne_zero σ.someVector_ne_zero
      (ρ.someVector_ray.trans (rayEquiv.apply_symm_apply ρ).symm)
      (σ.someVector_ray.trans (rayEquiv.apply_symm_apply σ).symm)).1 h

/-- The configuration of an `SL₂`-lift of a map (47) lies in the universal `A⁺` read on
`Farey.Ray`. -/
theorem mk_mem_comap_universal (g : Farey.Ray → SL(2, ℝ))
    (hg : Farey.IsDecoratedMap fun r => HopfAlgebra.SLTwo.firstCol (g r)) :
    configurationSpace.mk (fun r => PositiveSanity.flag (g r)) ∈
      configurationSpace.comap Farey.Ray.toRationalRay '' universalDecoratedTeichmuller
        HopfAlgebra.SLTwo.pinning HopfAlgebra.SLTwo.opposite HopfAlgebra.SLTwo.isOpposite := by
  refine ⟨Quotient.mk _ _, ⟨fun ρ => PositiveSanity.flag (g (rayEquiv.symm ρ)),
    isPositiveTwistedMap_of_isDecorated g hg, rfl⟩, ?_⟩
  show configurationSpace.mk
    (fun r => PositiveSanity.flag (g (rayEquiv.symm (rayEquiv r)))) = _
  simp only [Equiv.symm_apply_apply]

/-- The standard decoration is a positive twisted map `S¹(ℚ) → A(ℝ)` for `SL₂` (read along
`rayEquiv`). -/
theorem isPositiveTwistedMap_std :
    IsPositiveTwistedMap HopfAlgebra.SLTwo.pinning HopfAlgebra.SLTwo.opposite
      HopfAlgebra.SLTwo.isOpposite
      fun ρ => PositiveSanity.flag (stdLift (rayEquiv.symm ρ)) :=
  isPositiveTwistedMap_of_isDecorated stdLift
    (by simpa only [col_stdLift] using stdDecoration_isDecorated)

/-- The decorated Teichmüller space of `ℍ/Γ` for `SL₂`. -/
abbrev slTwoSpace (Γ : Subgroup SL(2, ℤ)) :=
  decoratedHigherTeichmullerSpace HopfAlgebra.SLTwo.pinning HopfAlgebra.SLTwo.opposite
    HopfAlgebra.SLTwo.isOpposite Γ

/-- Every configuration is fixed by the trivial group. -/
theorem mem_fixedConfigurations_bot {G A : Type*} [Group G] [MulAction G A]
    (x : configurationSpace G A Farey.Ray) :
    x ∈ fixedConfigurations G A Farey.Ray (⊥ : Subgroup SL(2, ℤ)) := by
  rintro ⟨g, hg⟩
  rw [Subgroup.mem_bot] at hg
  subst hg
  have h1 : (fun c : Farey.Ray => (⟨1, hg⟩ : (⊥ : Subgroup SL(2, ℤ)))⁻¹ • c) = id :=
    funext fun c => by
      change (1 : (⊥ : Subgroup SL(2, ℤ)))⁻¹ • c = c
      rw [inv_one, one_smul]
  rw [h1]
  induction x using Quotient.inductionOn
  rfl

/-- The standard configuration lies in the universal `A⁺_{SL₂}` (trivial `Γ`). -/
theorem std_mem_decoratedHigherTeichmullerSpace :
    configurationSpace.mk (fun r => PositiveSanity.flag (stdLift r)) ∈ slTwoSpace ⊥ :=
  ⟨mk_mem_comap_universal stdLift (by simpa only [col_stdLift] using stdDecoration_isDecorated),
    mem_fixedConfigurations_bot _⟩

/-- The ray of `(b, a)` for the ray of `(a, b)`: the orientation-reversing reflection of `S¹(ℚ)`. -/
def swapRay (r : Farey.Ray) : Farey.Ray :=
  ⟨![r.1 1, r.1 0], by
    simpa only [Fin.isValue, cons_val_zero, cons_val_one, Int.gcd_comm] using r.2⟩

/-- The orientation-reversed standard decoration `r ↦ (swap r | c(swap r))` is twisted but not
positive: its class is not in `A⁺_{SL₂}`. -/
theorem swap_not_mem_decoratedHigherTeichmullerSpace :
    configurationSpace.mk (fun r => PositiveSanity.flag (stdLift (swapRay r))) ∉ slTwoSpace ⊥ := by
  rintro ⟨⟨y, ⟨β, hβ, rfl⟩, hy⟩, -⟩
  have hy' : (Quotient.mk _ (β ∘ Farey.Ray.toRationalRay) :
      configurationSpace (HopfAlgebra.Points ℝ HopfAlgebra.SLTwo.RealCoord ℝ)
        (AffineFlag HopfAlgebra.SLTwo.pinning) Farey.Ray) =
      Quotient.mk _ (fun r => PositiveSanity.flag (stdLift (swapRay r))) := hy
  obtain ⟨h, hh⟩ := Quotient.exact hy'
  obtain ⟨h, rfl⟩ := HopfAlgebra.SLTwo.pt_surjective h
  have key : ∀ r, β r.toRationalRay = PositiveSanity.flag (h * stdLift (swapRay r)) :=
    fun r => (congrFun hh r).symm.trans (PositiveSanity.smul_flag _ _)
  have hcoh := PositiveSanity.isCoherentLift_of_reps 1 (fun i => ratVec (![rInf, rOne] i))
    (fun i => ratVec_ne_zero _) fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd hij (by decide) | norm_num [ratVec, rInf, rOne, ray]
  have hpair := ((PositiveSanity.isPositiveAffineConfiguration_iff_pair_triple _).mp
    (hβ.2.2 2 _ _ hcoh) [HopfAlgebra.SLTwo.simple]
    ((HopfAlgebra.SLTwo.isReducedWord_iff _).2 rfl)).1 0 1 (by decide)
  rw [PositiveSanity.weylWordLift_simple] at hpair
  change IsPositiveAffinePair _ _ (β rInf.toRationalRay) (β rOne.toRationalRay) at hpair
  rw [key, key, PositiveSanity.isPositiveAffinePair_iff] at hpair
  have hd := h.2
  rw [det_fin_two] at hd
  simp only [HopfAlgebra.SLTwo.det2, col_mul, col_stdLift] at hpair
  norm_num [stdDecoration, swapRay, rInf, rOne, ray] at hpair
  nlinarith [hpair, hd]

/-- `SL(2, ℤ)` acts on `S¹(ℚ)` commuting with `s` and preserving `det`, so the `A⁺` of `ℍ/Γ` is
defined for every `Γ ≤ SL(2, ℤ)`. -/
theorem smul_neg_and_det (γ : SL(2, ℤ)) (r r' : Farey.Ray) :
    γ • (-r) = -(γ • r) ∧ (γ • r).det (γ • r') = r.det r' := by
  refine ⟨Subtype.ext (mulVec_neg r.1 γ.1 : γ.1 *ᵥ -r.1 = -(γ.1 *ᵥ r.1)), ?_⟩
  have hd := γ.2
  rw [det_fin_two] at hd
  change (γ.1 *ᵥ r.1) 0 * (γ.1 *ᵥ r'.1) 1 - (γ.1 *ᵥ r.1) 1 * (γ.1 *ᵥ r'.1) 0 = _
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Farey.Ray.det]
  linear_combination (r.1 0 * r'.1 1 - r.1 1 * r'.1 0) * hd

/-- The action is the linear one: `T • (0, 1) = (1, 1)`. -/
theorem T_smul_rZero : ModularGroup.T • rZero = rOne := by
  refine Subtype.ext (funext fun i => ?_)
  change (ModularGroup.T.1 *ᵥ ![0, 1]) i = ![1, 1] i
  rw [ModularGroup.coe_T]
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `T⁻¹` fixes the ray of `∞`. -/
theorem T_inv_smul_rInf : ModularGroup.T⁻¹ • rInf = rInf := by
  refine Subtype.ext (funext fun i => ?_)
  change ((ModularGroup.T⁻¹ : SL(2, ℤ)).1 *ᵥ ![1, 0]) i = ![1, 0] i
  rw [ModularGroup.coe_T_inv]
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- `T⁻¹` sends the ray of `1` to the ray of `0`. -/
theorem T_inv_smul_rOne : ModularGroup.T⁻¹ • rOne = rZero := by
  refine Subtype.ext (funext fun i => ?_)
  change ((ModularGroup.T⁻¹ : SL(2, ℤ)).1 *ᵥ ![1, 1]) i = ![0, 1] i
  rw [ModularGroup.coe_T_inv]
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The standard decoration doubled at `±(0, 1)` (over the cusp `0`). -/
def dblVec (r : Farey.Ray) : Fin 2 → ℝ := fun i => (if r.1 0 = 0 then 2 else 1) * (r.1 i : ℝ)

/-- The doubled decoration is a map (47). -/
theorem dblVec_isDecorated : Farey.IsDecoratedMap dblVec := by
  refine ⟨fun r => funext fun i => ?_, fun r r' h => ?_⟩
  · simp only [dblVec, coe_neg, Pi.neg_apply, neg_eq_zero, Int.cast_neg, mul_neg]
  · have e : dblVec r 0 * dblVec r' 1 - dblVec r 1 * dblVec r' 0 =
        (if r.1 0 = 0 then (2 : ℝ) else 1) * (if r'.1 0 = 0 then 2 else 1) *
          ((r.det r' : ℤ) : ℝ) := by
      simp only [dblVec, Farey.Ray.det]; push_cast; ring
    rw [e]
    have h' : (0 : ℝ) < ((r.det r' : ℤ) : ℝ) := by exact_mod_cast h
    refine mul_pos (mul_pos ?_ ?_) h' <;> split_ifs <;> norm_num

/-- The doubled decoration takes nonzero values. -/
theorem dblVec_sq_pos (r : Farey.Ray) : 0 < dblVec r 0 ^ 2 + dblVec r 1 ^ 2 := by
  have hr : (0 : ℝ) < (r.1 0 : ℝ) ^ 2 + (r.1 1 : ℝ) ^ 2 := by
    rcases eq_or_ne (r.1 0) 0 with h0 | h0
    · have h1 : r.1 1 ≠ 0 := fun h1 => by
        have := r.2
        rw [h0, h1] at this
        norm_num at this
      have : (0 : ℝ) < (r.1 1 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (r.1 0 : ℝ)]
    · have : (0 : ℝ) < (r.1 0 : ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (r.1 1 : ℝ)]
  have e : dblVec r 0 ^ 2 + dblVec r 1 ^ 2 =
      (if r.1 0 = 0 then (2 : ℝ) else 1) ^ 2 * ((r.1 0 : ℝ) ^ 2 + (r.1 1 : ℝ) ^ 2) := by
    simp only [dblVec]; ring
  rw [e]
  have hs : (0 : ℝ) < (if r.1 0 = 0 then 2 else 1) := by split_ifs <;> norm_num
  positivity

/-- An `SL₂`-lift of the doubled decoration. -/
def dblLift (r : Farey.Ray) : SL(2, ℝ) :=
  PositiveSanity.vecSL (dblVec r) (dblVec_sq_pos r)

/-- Under a nontrivial `Γ` the `Γ`-fixedness clause excludes points: the standard decoration doubled
at `±(0, 1)` is in the universal `A⁺_{SL₂}` but not in `A⁺` of `ℍ/⟨T⟩` (a `g ∈ SL₂(ℝ)` realising
`T`-invariance would fix `(1, 0)` and send `(1, 1)` to `(0, 2)`, so `det g = 2`). -/
theorem gamma_excludes :
    ∃ x, x ∈ slTwoSpace ⊥ ∧ x ∉ slTwoSpace (Subgroup.zpowers ModularGroup.T) := by
  refine ⟨configurationSpace.mk fun r => PositiveSanity.flag (dblLift r),
    ⟨mk_mem_comap_universal dblLift
      (by simpa only [dblLift, PositiveSanity.firstCol_vecSL] using dblVec_isDecorated),
      mem_fixedConfigurations_bot _⟩, fun ⟨_, hfix⟩ => ?_⟩
  have hT := hfix ⟨ModularGroup.T, Subgroup.mem_zpowers _⟩
  have hT' : (Quotient.mk _ (fun r => PositiveSanity.flag (dblLift (ModularGroup.T⁻¹ • r))) :
      configurationSpace (HopfAlgebra.Points ℝ HopfAlgebra.SLTwo.RealCoord ℝ)
        (AffineFlag HopfAlgebra.SLTwo.pinning) Farey.Ray) =
      Quotient.mk _ (fun r => PositiveSanity.flag (dblLift r)) := hT
  obtain ⟨g, hg⟩ := Quotient.exact hT'
  obtain ⟨g, rfl⟩ := HopfAlgebra.SLTwo.pt_surjective g
  have e : ∀ r, HopfAlgebra.SLTwo.firstCol (g * dblLift r) =
      dblVec (ModularGroup.T⁻¹ • r) := fun r => by
    have : HopfAlgebra.SLTwo.pt g • PositiveSanity.flag (dblLift r) =
        PositiveSanity.flag (dblLift (ModularGroup.T⁻¹ • r)) := congrFun hg r
    rw [PositiveSanity.smul_flag, PositiveSanity.flag_eq_flag_iff] at this
    rw [this, dblLift, PositiveSanity.firstCol_vecSL]
  have e0 := e rInf
  have e1 := e rOne
  rw [T_inv_smul_rInf] at e0
  rw [T_inv_smul_rOne] at e1
  have a0 := congrFun e0 0
  have a1 := congrFun e0 1
  have b0 := congrFun e1 0
  have b1 := congrFun e1 1
  have hd := g.2
  rw [det_fin_two] at hd
  simp only [col_mul, dblLift, PositiveSanity.firstCol_vecSL] at a0 a1 b0 b1
  norm_num [dblVec, rInf, rOne, rZero, ray] at a0 a1 b0 b1
  nlinarith [a0, a1, b0, b1, hd]

/-- The rescaling is a right action: rescaling by `h` then `h'` is rescaling by `h h'`. -/
theorem decorationRescale_rescale {G : Type*} [Group G] {U T : Subgroup G} {C : Type*}
    (hT : T ≤ Subgroup.normalizer (U : Set G)) (h h' : C → T) (α : C → G ⧸ U) :
    HigherTeichmuller.decorationRescale hT h' (HigherTeichmuller.decorationRescale hT h α) =
      HigherTeichmuller.decorationRescale hT (h * h') α := by
  funext c
  simp only [HigherTeichmuller.decorationRescale]
  rw [smul_smul]
  congr 1

/-- On representatives, rescaling is right multiplication: `[g] ↦ [g t]`. -/
theorem decorationRescale_mk {G : Type*} [Group G] {U T : Subgroup G} {C : Type*}
    (hT : T ≤ Subgroup.normalizer (U : Set G)) (t : C → T) (g : C → G) (c : C) :
    HigherTeichmuller.decorationRescale hT t (fun c => (g c : G ⧸ U)) c =
      ((g c * t c : G) : G ⧸ U) :=
  rfl

/-- Rescaling commutes with the left `G`-action, so it descends to configurations. -/
theorem decorationRescale_smul {G : Type*} [Group G] {U T : Subgroup G} {C : Type*}
    (hT : T ≤ Subgroup.normalizer (U : Set G)) (t : C → T) (g : G) (x : C → G ⧸ U) :
    HigherTeichmuller.decorationRescale hT t (fun c => g • x c) =
      fun c => g • HigherTeichmuller.decorationRescale hT t x c := by
  obtain ⟨f, rfl⟩ : ∃ f : C → G, x = fun c => (f c : G ⧸ U) :=
    ⟨fun c => (x c).out, funext fun c => (QuotientGroup.out_eq' _).symm⟩
  funext c
  change ((g * f c * t c : G) : G ⧸ U) = g • ((f c * t c : G) : G ⧸ U)
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]

/-- The modular group identifies a point with its translates. -/
theorem positiveModuli_mk_smul (X : AlgebraicGeometry.PositiveSpace.{0}) (α₀ : X.G)
    (γ : Aut α₀) (x : X.points α₀ {x : ℝ // 0 < x}) :
    (Quotient.mk'' (γ • x) : X.positiveModuli α₀) = Quotient.mk'' x :=
  Quotient.sound' ⟨γ, rfl⟩

/-- With trivial modular group, `M = X(ℝ>0)`: nothing else is identified. -/
theorem positiveModuli_mk_injective (X : AlgebraicGeometry.PositiveSpace.{0}) (α₀ : X.G)
    [Subsingleton (Aut α₀)] :
    Function.Injective (Quotient.mk'' : X.points α₀ {x : ℝ // 0 < x} → X.positiveModuli α₀) :=
  fun x y h => by
    obtain ⟨γ, hγ⟩ := Quotient.exact' h
    rw [← hγ]
    simp only [Subsingleton.elim γ 1, one_smul]

end HigherTeichmullerSanity
