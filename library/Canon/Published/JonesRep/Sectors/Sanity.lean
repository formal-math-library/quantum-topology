import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.JonesRep.JointBase
import Canon.Lemmas.JonesRep.SeedJoint
import Canon.Published.JonesRep.Sectors

/-!
# Tests for the Jones representation on its sectors

The values on the generators of the Temperley–Lieb algebra and of the braid group, the two
eigenvalues of a generator in both normalisations, and examples for `r = 4`. The closed image is the
smallest closed group that contains the image; it is compact. Its Lie algebra consists of
skew-adjoint families; it is zero for two strands and `r = 4`, where the image is finite, and not
zero for three strands and `r = 5`.
-/

namespace Published.JonesRep

open scoped Matrix.Norms.L2Operator

variable {r n : ℕ}

section TemperleyLieb

/-- Value. The generator `E_{i+1}` acts on the sector of `ℓ` by the matrix `Φ_{i+1}`. -/
theorem tlHom_e (i : Fin (n - 1)) (ℓ : Fin r) :
    tlHom r n (TemperleyLieb.e ℂ _ n i) ℓ = (JonesRep.tl r n ℓ i).map Complex.ofReal := by
  rw [tlHom, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Value. For `r = 4` and three strands the first generator has the coefficient zero at the walk
`1, 2, 3, 2`, which does not return after two steps. -/
theorem tlHom_four_three_zero (q : JonesRep.Path 4 3 2) (hq : q.1 = ![1, 2, 3, 2]) :
    tlHom 4 3 (TemperleyLieb.e ℂ _ 3 0) (2 : Fin 4) q q = 0 := by
  rw [tlHom_e, Matrix.map_apply, JonesRep.tl_eq_zero_of_vertex_ne, Complex.ofReal_zero]
  have h0 : q.vertex 0 = (q.1 ⟨0, by norm_num⟩ : ℕ) := q.vertex_eq _
  have h2 : q.vertex 2 = (q.1 ⟨2, by norm_num⟩ : ℕ) := q.vertex_eq _
  change q.vertex 0 ≠ q.vertex 2
  rw [h0, h2, hq]
  decide

end TemperleyLieb

section Braid

/-- Value. The generator `σ_{i+1}` acts on the sector of `ℓ` by the matrix `A Φ_{i+1} + A⁻¹`. -/
theorem sector_σ (ℓ : ℕ) (i : Fin (n - 1)) :
    (sector r n ℓ (Braid.BraidGroup.σ i) : Matrix _ _ ℂ) = JonesRep.braidMatrix r n ℓ i := by
  rw [sector, Braid.BraidGroup.lift_σ]

/-- Value. For `r = 4` and two strands the generator acts on the sector of `3` by `A⁻¹`. -/
theorem sector_four_two_three : (sector 4 2 3 (Braid.BraidGroup.σ 0) : Matrix _ _ ℂ) =
    (JonesRep.kauffmanA 4)⁻¹ • (1 : Matrix (JonesRep.Path 4 2 3) (JonesRep.Path 4 2 3) ℂ) :=
  (sector_σ 3 0).trans JonesRep.braidMatrix_four_two_three_eq

/-- Value. For `r = 4` and two strands the generator acts on the sector of `1` by `-A³`. -/
theorem sector_four_two_one : (sector 4 2 1 (Braid.BraidGroup.σ 0) : Matrix _ _ ℂ) =
    (-JonesRep.kauffmanA 4 ^ 3) • (1 : Matrix (JonesRep.Path 4 2 1) (JonesRep.Path 4 2 1) ℂ) :=
  (sector_σ 1 0).trans JonesRep.braidMatrix_four_two_one_eq

/-- Property. The Jones representation is the direct sum of its sectors. -/
theorem rep_apply (β : Braid.BraidGroup n) (ℓ : Fin r) : rep r n β ℓ = sector r n ℓ β :=
  rfl

/-- Property. The braid group acts through the Temperley–Lieb algebra by `σ ↦ A E + A⁻¹`. -/
theorem toMatrices_rep_σ (i : Fin (n - 1)) : toMatrices r n (rep r n (Braid.BraidGroup.σ i)) =
    JonesRep.kauffmanA r • tlHom r n (TemperleyLieb.e ℂ _ n i) +
      (JonesRep.kauffmanA r)⁻¹ • 1 := by
  funext ℓ
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.one_apply, tlHom_e]
  exact sector_σ ℓ i

/-- Example. For `r = 4` and three strands the image is not commutative. -/
theorem rep_four_three_not_commute :
    rep 4 3 (Braid.BraidGroup.σ 0) * rep 4 3 (Braid.BraidGroup.σ 1) ≠
      rep 4 3 (Braid.BraidGroup.σ 1) * rep 4 3 (Braid.BraidGroup.σ 0) := by
  intro h
  have h1 := congrArg Subtype.val (congrFun h (2 : Fin 4))
  rw [Pi.mul_apply, Pi.mul_apply, Submonoid.coe_mul, Submonoid.coe_mul, rep_apply, rep_apply] at h1
  have h2 := sector_σ (r := 4) (n := 3) 2 0
  have h3 := sector_σ (r := 4) (n := 3) 2 1
  refine JonesRep.braidMatrix_four_three_two_not_commute ?_
  rw [← h2, ← h3]
  exact h1

/-- Property. The image of a Temperley–Lieb generator satisfies `E² = d E` with `d = 2 cos(π/r)`. -/
theorem tlHom_e_mul_self (i : Fin (n - 1)) :
    tlHom r n (TemperleyLieb.e ℂ _ n i) * tlHom r n (TemperleyLieb.e ℂ _ n i) =
      ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) • tlHom r n (TemperleyLieb.e ℂ _ n i) := by
  funext ℓ
  rw [Pi.mul_apply, Pi.smul_apply, tlHom_e]
  exact JonesRep.tl_map_mul_self i

/-- Property. A generator has no other eigenvalues than `A⁻¹` and `-A³`. -/
theorem rep_σ_eigenvalues (i : Fin (n - 1)) :
    (toMatrices r n (rep r n (Braid.BraidGroup.σ i)) - (JonesRep.kauffmanA r)⁻¹ • 1) *
      (toMatrices r n (rep r n (Braid.BraidGroup.σ i)) + JonesRep.kauffmanA r ^ 3 • 1) = 0 := by
  have hA := JonesRep.kauffmanA_ne_zero r
  have hd := JonesRep.kauffmanA_sq_add_inv_sq r
  have hd' : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) =
      -(JonesRep.kauffmanA r ^ 2 + (JonesRep.kauffmanA r)⁻¹ ^ 2) := by rw [hd, neg_neg]
  have hE := tlHom_e_mul_self (r := r) (n := n) i
  have h0 : JonesRep.kauffmanA r * JonesRep.kauffmanA r * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) +
      JonesRep.kauffmanA r * ((JonesRep.kauffmanA r)⁻¹ + JonesRep.kauffmanA r ^ 3) = 0 := by
    rw [hd']
    field_simp
    ring
  rw [toMatrices_rep_σ, add_sub_cancel_right, add_assoc, ← add_smul, mul_add, smul_mul_smul_comm,
    hE, smul_mul_smul_comm, mul_one, smul_smul, ← add_smul, h0, zero_smul]

/-- Property. In the normalisation of Freedman, Larsen and Wang, with `q = e^{2πi/r}` and the
projection `e = E / d`, the generator acts by `q - (1 + q) e`. It is `A⁻³` times the one used
here. -/
theorem smul_rep_σ (hr : 3 ≤ r) (i : Fin (n - 1)) :
    (JonesRep.kauffmanA r)⁻¹ ^ 3 • toMatrices r n (rep r n (Braid.BraidGroup.σ i)) =
      Complex.exp (2 * Real.pi * Complex.I / r) • 1 -
        (1 + Complex.exp (2 * Real.pi * Complex.I / r)) •
          (((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)⁻¹ •
            tlHom r n (TemperleyLieb.e ℂ _ n i)) := by
  have hA := JonesRep.kauffmanA_ne_zero r
  have hd := JonesRep.kauffmanA_sq_add_inv_sq r
  have hd' : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) =
      -(JonesRep.kauffmanA r ^ 2 + (JonesRep.kauffmanA r)⁻¹ ^ 2) := by rw [hd, neg_neg]
  have hq : Complex.exp (2 * Real.pi * Complex.I / r) = (JonesRep.kauffmanA r)⁻¹ ^ 4 := by
    rw [JonesRep.kauffmanA, mul_inv, mul_pow, inv_pow, Complex.I_pow_four, inv_one, one_mul,
      ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hd0 : ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ≠ 0 := by
    have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h1 : 0 < Real.cos (Real.pi / r) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have := Real.pi_pos
        have : 0 < Real.pi / r := by positivity
        linarith
      · rw [div_lt_div_iff₀ (by linarith) two_pos]
        nlinarith [Real.pi_pos]
    exact_mod_cast (by positivity : (2 * Real.cos (Real.pi / r)) ≠ 0)
  have h2 : (1 + (JonesRep.kauffmanA r)⁻¹ ^ 4) * ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ)⁻¹ =
      -(JonesRep.kauffmanA r)⁻¹ ^ 2 := by
    rw [← div_eq_mul_inv, div_eq_iff hd0, hd']
    field_simp
  rw [toMatrices_rep_σ, hq, smul_smul, h2, smul_add, smul_smul, smul_smul, neg_smul, sub_neg_eq_add,
    add_comm]
  congr 2
  field_simp

end Braid

section ClosedImage

/-- Property. The closed image contains the image of every braid. -/
theorem rep_mem_closedImage (β : Braid.BraidGroup n) : rep r n β ∈ closedImage r n :=
  Subgroup.le_topologicalClosure _ ⟨β, rfl⟩

/-- Property. The closed image is compact. -/
theorem isCompact_closedImage (r n : ℕ) : IsCompact
    (closedImage r n : Set (∀ ℓ : Fin r, Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ)) := by
  have h : ∀ ℓ : Fin r, CompactSpace (Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ) := fun ℓ =>
    isCompact_iff_compactSpace.1 Gauge.isCompact_unitaryGroup
  exact (Subgroup.isClosed_topologicalClosure (rep r n).range).isCompact

/-- Property. The closed image is the smallest closed group that contains the images of the Artin
generators. -/
theorem closedImage_le (K : Subgroup (∀ ℓ : Fin r, Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ))
    (hK : IsClosed (K : Set (∀ ℓ : Fin r, Matrix.unitaryGroup (JonesRep.Path r n ℓ) ℂ)))
    (h : ∀ i : Fin (n - 1), rep r n (Braid.BraidGroup.σ i) ∈ K) :
    closedImage r n ≤ K := by
  refine Subgroup.topologicalClosure_minimal _ ?_ hK
  rw [MonoidHom.range_eq_map, ← Braid.BraidGroup.closure_range_σ, MonoidHom.map_closure,
    Subgroup.closure_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact h i

/-- Property. The elements of the Lie algebra are families of skew-adjoint matrices. -/
theorem star_eq_neg_of_mem_closedImageLie
    {X : ∀ ℓ : Fin r, Matrix (JonesRep.Path r n ℓ) (JonesRep.Path r n ℓ) ℂ}
    (hX : X ∈ closedImageLie r n) : star X = -X := by
  have h : X ∈ JonesRep.lieSet
      (((closedImage r n).toSubmonoid.map (toMatrices r n) : Submonoid _) : Set _) := hX
  refine JonesRep.star_eq_neg_of_mem_lieSet ?_ h
  rintro _ ⟨u, -, rfl⟩
  funext ℓ
  exact Unitary.star_mul_self_of_mem (u ℓ).2

/-- A one-parameter group in a finite set is constant. -/
theorem eq_zero_of_finite {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {H : Set 𝔸} (hH : H.Finite) {X : 𝔸} (hX : X ∈ JonesRep.lieSet H) : X = 0 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have h1 : ∀ t : ℝ, NormedSpace.exp (t • X) = 1 := by
    intro t
    have h2 := isPreconnected_univ.constant_of_mapsTo hH.isDiscrete
      (f := fun t : ℝ => NormedSpace.exp (t • X))
      ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).continuousOn)
      (fun t _ => hX t) (Set.mem_univ t) (Set.mem_univ 0)
    rw [h2, zero_smul, NormedSpace.exp_zero]
  have h3 := JonesRep.hasDerivAt_exp_smul_zero X
  simp only [h1] at h3
  exact h3.unique (hasDerivAt_const _ _)

/-- Example. For `r = 4` and two strands the image of the braid group is finite. -/
theorem finite_range_rep_four_two : (Set.range (rep 4 2)).Finite := by
  have h0 (ℓ : ℕ) : sector 4 2 ℓ (Braid.BraidGroup.σ 0) ^ 16 = 1 := by
    refine Subtype.ext ?_
    rw [SubmonoidClass.coe_pow, sector_σ]
    exact JonesRep.braidMatrix_four_two_pow_sixteen ℓ
  have h1 : rep 4 2 (Braid.BraidGroup.σ 0) ^ 16 = 1 := funext fun ℓ => h0 ℓ
  have h2 : (rep 4 2).range = Subgroup.zpowers (rep 4 2 (Braid.BraidGroup.σ 0)) := by
    rw [MonoidHom.range_eq_map, ← Braid.BraidGroup.closure_range_σ, MonoidHom.map_closure,
      Subgroup.zpowers_eq_closure]
    congr 1
    ext u
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain rfl : i = 0 := Fin.ext (by omega)
      rfl
    · rintro rfl
      exact ⟨_, ⟨0, rfl⟩, rfl⟩
  rw [← MonoidHom.coe_range, h2]
  exact finite_zpowers.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨16, by norm_num, h1⟩)

/-- Example. For `r = 4` and two strands the Lie algebra of the closed image is zero. -/
theorem eq_zero_of_mem_closedImageLie_four_two
    {X : ∀ ℓ : Fin 4, Matrix (JonesRep.Path 4 2 ℓ) (JonesRep.Path 4 2 ℓ) ℂ}
    (hX : X ∈ closedImageLie 4 2) : X = 0 := by
  have hcl : (closedImage 4 2 : Set (∀ ℓ : Fin 4, Matrix.unitaryGroup (JonesRep.Path 4 2 ℓ) ℂ)) =
      Set.range (rep 4 2) := finite_range_rep_four_two.isClosed.closure_eq
  have hfin : (((closedImage 4 2).toSubmonoid.map (toMatrices 4 2) : Submonoid _) : Set
      (∀ ℓ : Fin 4, Matrix (JonesRep.Path 4 2 ℓ) (JonesRep.Path 4 2 ℓ) ℂ)).Finite := by
    refine Set.Finite.image _ ?_
    have h := finite_range_rep_four_two
    rwa [← hcl] at h
  exact eq_zero_of_finite hfin hX

/-- In an algebra with the Temperley–Lieb relations between `E` and `F`, compress the difference of
`(A E + A⁻¹) (A⁻¹ F + A)` and its inverse by `E`. -/
theorem compress {R : Type*} [Ring R] [Algebra ℂ R] {E F : R} {A d : ℂ} (hA : A ≠ 0)
    (hE : E * E = d • E) (h1 : E * F * E = E) :
    E * ((A • E + A⁻¹ • (1 : R)) * (A⁻¹ • F + A • (1 : R)) -
      (A • F + A⁻¹ • (1 : R)) * (A⁻¹ • E + A • (1 : R))) * E =
      ((A ^ 2 - A⁻¹ ^ 2) * (d ^ 2 - 1)) • E := by
  have h5 : E * (F * E) = E := by rw [← mul_assoc, h1]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    smul_smul, mul_assoc, h5, hE]
  match_scalars
  field_simp
  ring

/-- Example. For `r = 5` and three strands the Lie algebra of the closed image is not zero. -/
theorem exists_mem_closedImageLie_five_three_ne_zero : ∃ X ∈ closedImageLie 5 3, X ≠ 0 := by
  have hA := JonesRep.kauffmanA_ne_zero 5
  have hd := JonesRep.kauffmanA_sq_add_inv_sq 5
  have hE := tlHom_e_mul_self (r := 5) (n := 3) 0
  have hF := tlHom_e_mul_self (r := 5) (n := 3) 1
  have h1 : tlHom 5 3 (TemperleyLieb.e ℂ _ 3 0) * tlHom 5 3 (TemperleyLieb.e ℂ _ 3 1) *
      tlHom 5 3 (TemperleyLieb.e ℂ _ 3 0) = tlHom 5 3 (TemperleyLieb.e ℂ _ 3 0) := by
    funext ℓ
    rw [Pi.mul_apply, Pi.mul_apply, tlHom_e, tlHom_e]
    exact JonesRep.tl_map_mul_mul_self rfl
  have h2 : tlHom 5 3 (TemperleyLieb.e ℂ _ 3 1) * tlHom 5 3 (TemperleyLieb.e ℂ _ 3 0) *
      tlHom 5 3 (TemperleyLieb.e ℂ _ 3 1) = tlHom 5 3 (TemperleyLieb.e ℂ _ 3 1) := by
    funext ℓ
    rw [Pi.mul_apply, Pi.mul_apply, tlHom_e, tlHom_e]
    exact JonesRep.tl_map_mul_mul_self' rfl
  have hinv : toMatrices 5 3 (rep 5 3 (Braid.BraidGroup.σ 1)⁻¹) =
      (JonesRep.kauffmanA 5)⁻¹ • tlHom 5 3 (TemperleyLieb.e ℂ _ 3 1) +
        JonesRep.kauffmanA 5 • 1 := by
    have h3 : toMatrices 5 3 (rep 5 3 (Braid.BraidGroup.σ 1)⁻¹) *
        toMatrices 5 3 (rep 5 3 (Braid.BraidGroup.σ 1)) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    have h4 := JonesRep.mul_inv_of_temperleyLieb hA hd hF
    rw [← toMatrices_rep_σ] at h4
    exact left_inv_eq_right_inv h3 h4
  refine ⟨_, JonesRep.sub_mem_lieSet_of_temperleyLieb le_rfl (by norm_num) (by norm_num) hE hF h1 h2
    (isClosed_map_toMatrices 5 3) fun k => ?_, fun h0 => ?_⟩
  · refine ⟨rep 5 3 (Braid.BraidGroup.σ 0 * (Braid.BraidGroup.σ 1)⁻¹) ^ k,
      pow_mem (rep_mem_closedImage _) k, ?_⟩
    rw [map_pow, map_mul, map_mul, toMatrices_rep_σ, hinv]
  · have h3 := compress hA hE h1
    rw [h0, mul_zero, zero_mul] at h3
    rcases smul_eq_zero.1 h3.symm with h4 | h4
    · rcases mul_eq_zero.1 h4 with h5 | h5
      · exact JonesRep.kauffmanA_sq_sub_inv_sq_ne_zero (by norm_num) h5
      · have h6 : (2 * Real.cos (Real.pi / (5 : ℕ))) ^ 2 - 1 = 0 := by exact_mod_cast h5
        rw [Nat.cast_ofNat, Real.cos_pi_div_five] at h6
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    · let q : JonesRep.Path 5 3 2 := ⟨![1, 2, 1, 2], by decide⟩
      have h7 : (JonesRep.tl 5 3 2 0).map Complex.ofReal = 0 :=
        (tlHom_e 0 2).symm.trans (congrFun h4 2)
      have h8 : JonesRep.tl 5 3 2 0 q q = 0 :=
        Complex.ofReal_eq_zero.1 (congrFun (congrFun h7 q) q)
      have h9 := JonesRep.tl_diag 0 q rfl
      rw [h8] at h9
      have h10 : 0 < JonesRep.weight 5 2 / JonesRep.weight 5 1 :=
        div_pos (JonesRep.weight_pos (by norm_num) (by norm_num))
          (JonesRep.weight_pos (by norm_num) (by norm_num))
      exact h10.ne h9

end ClosedImage

end Published.JonesRep
