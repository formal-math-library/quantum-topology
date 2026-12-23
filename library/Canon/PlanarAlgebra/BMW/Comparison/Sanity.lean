import Canon.PlanarAlgebra.BMW.Comparison
import Canon.Lemmas.BMW.SmallStrands

/-!
# Tests for the comparison map from the Birman–Murakami–Wenzl algebras to the planar algebra BMW

* Values: the generators go to the placed boxes and to the cup above the cap, on two and three
  strings to `R` on the first two strings and to `Q` on the last two.
* The comparison map is the only algebra map with these values on the crossing generators.
* The dependent theorem: on at least one string it is bijective, and it is the inverse of the
  homomorphism of the source, which takes the placed boxes to the generators and their inverses,
  also when the value of a closed string is imposed beside the relations, as in the theorem on
  the planar algebra BMW (`comparison_inverse_of_insert_loop`).
* Relations of the planar algebra read off through the map: the square of a crossing, the value
  of a closed string, the twist.
* What fails: the map does not send `g 0` to the other label, and no algebra map does so unless
  `a⁻¹ = a` (`inv_eq_of_map_g_eq_other_label`); the image of a cup–cap generator is
  not zero, the images of the two crossing generators on three strings differ and do not
  commute.
* No string: the map is the inclusion of the scalars.
-/

namespace PlanarAlgebraB.BMW.ComparisonSanity

open BMWAlgebraB

variable (a x : ℂˣ)

/-! ### Values -/

section values

variable {n : ℕ}

/-- The comparison map sends the generator `g i` to `R` placed on the strings `i`, `i + 1` when
`i` is even and to `Q` placed there when `i` is odd. -/
theorem comparison_g (i : Fin (n - 1)) :
    comparison a x n (g a x i) =
      Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
        (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)) :=
  lift_g ..

/-- The comparison map sends the inverse of the generator `g i` to the other label placed on
the strings `i`, `i + 1`: to `Q` when `i` is even and to `R` when `i` is odd. -/
theorem comparison_g_inv (i : Fin (n - 1)) :
    comparison a x n (((g a x i)⁻¹ : (BMWAlgebraB ℂ a x n)ˣ) : BMWAlgebraB ℂ a x n) =
      Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
        (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i)) :=
  lift_g_inv ..

/-- The comparison map sends the generator `e i` to the cup above the cap on the strings `i`,
`i + 1`. -/
theorem comparison_e (i : Fin (n - 1)) :
    comparison a x n (e a x i) =
      Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
        (TangleB.ofWord [Slice.cup i, Slice.cap i] (valid_cup_cap i))) :=
  lift_e ..

end values

/-- On two strings the generator goes to the box `R`. -/
theorem comparison_two_g :
    comparison a x 2 (g (n := 2) a x 0) =
      Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) :=
  comparison_g a x (n := 2) 0

/-- On three strings the first generator goes to `R` placed on the first two strings. -/
theorem comparison_three_g_zero :
    comparison a x 3 (g (n := 3) a x 0) =
      Presented.mk ℂ (relations a (x : ℂ)) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) :=
  comparison_g a x (n := 3) 0

/-- On three strings the second generator goes to `Q` placed on the last two strings: the region
between the first two strings is shaded, and the crossing there is `Q` after a quarter turn. -/
theorem comparison_three_g_one :
    comparison a x 3 (g (n := 3) a x 1) =
      Presented.mk ℂ (relations a (x : ℂ)) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) :=
  comparison_g a x (n := 3) 1

/-! ### Uniqueness -/

/-- An algebra map from the Birman–Murakami–Wenzl algebra that sends every crossing generator to
the crossing of the planar algebra on the same strings is the comparison map. -/
theorem eq_comparison_of_forall_g {n : ℕ}
    (φ : BMWAlgebraB ℂ a x n →ₐ[ℂ] Presented ℂ (relations a (x : ℂ)) n)
    (hφ : ∀ i : Fin (n - 1), φ (g a x i) =
      Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
        (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i))) :
    φ = comparison a x n :=
  algHom_ext_g a x fun i => (hφ i).trans (comparison_g a x i).symm

/-! ### The dependent theorem -/

section bijective

variable {n : ℕ}

/-- A homomorphism from the algebra of the planar algebra to the Birman–Murakami–Wenzl algebra
that takes the placed boxes to the generators and their inverses, as the homomorphism of the
source does, is a left inverse of the comparison map. -/
theorem comp_comparison_eq_id
    (φ : Presented ℂ (relations a (x : ℂ)) n →ₐ[ℂ] BMWAlgebraB ℂ a x n)
    (hφ : ∀ i : Fin (n - 1),
      φ (Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then g a x i else (g a x i)⁻¹ : (BMWAlgebraB ℂ a x n)ˣ) ∧
        φ (Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (g a x i)⁻¹ else g a x i : (BMWAlgebraB ℂ a x n)ˣ)) :
    φ.comp (comparison a x n) = AlgHom.id ℂ _ := by
  refine algHom_ext_g a x fun i => ?_
  rw [AlgHom.comp_apply, comparison_g, AlgHom.id_apply]
  by_cases h : (i : ℕ) % 2 = 0
  · rw [if_pos h, (hφ i).1, if_pos h]
  · rw [if_neg h, (hφ i).2, if_neg h]

/-- On at least one string the comparison map is bijective: the algebra on `n` strings of the
planar algebra BMW is the Birman–Murakami–Wenzl algebra on `n` strands. -/
theorem comparison_bijective (hn : 1 ≤ n) : Function.Bijective (comparison a x n) := by
  obtain ⟨f, hf⟩ := exists_algEquiv_presented_of_pos a x hn
  have h := comp_comparison_eq_id a x f.toAlgHom hf
  have hinv : ∀ y, f (comparison a x n y) = y := fun y => AlgHom.congr_fun h y
  refine ⟨fun y z hyz => ?_, fun w => ⟨f w, ?_⟩⟩
  · rw [← hinv y, ← hinv z, hyz]
  · exact f.injective (hinv _)

/-- On at least one string the comparison map is the inverse of the homomorphism of the source,
from the algebra of the planar algebra to the Birman–Murakami–Wenzl algebra, which takes `R`
placed on two neighbouring strings to the generator or its inverse, as the shading asks, and
`Q` to the other one. -/
theorem comparison_comp_eq_id (hn : 1 ≤ n)
    (φ : Presented ℂ (relations a (x : ℂ)) n →ₐ[ℂ] BMWAlgebraB ℂ a x n)
    (hφ : ∀ i : Fin (n - 1),
      φ (Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then g a x i else (g a x i)⁻¹ : (BMWAlgebraB ℂ a x n)ˣ) ∧
        φ (Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (g a x i)⁻¹ else g a x i : (BMWAlgebraB ℂ a x n)ˣ)) :
    (comparison a x n).comp φ = AlgHom.id ℂ _ := by
  refine AlgHom.ext fun w => ?_
  obtain ⟨y, rfl⟩ := (comparison_bijective a x hn).2 w
  have h := AlgHom.congr_fun (comp_comparison_eq_id a x φ hφ) y
  rw [AlgHom.comp_apply, AlgHom.id_apply] at h
  rw [AlgHom.comp_apply, AlgHom.id_apply, h]

/-- The algebra on `n ≥ 1` strings of the planar algebra BMW has dimension
`1 · 3 · 5 ⋯ (2 n - 1)`, the dimension of the Birman–Murakami–Wenzl algebra. -/
theorem finrank_presented (hn : 1 ≤ n) :
    Module.finrank ℂ (Presented ℂ (relations a (x : ℂ)) n) = Nat.doubleFactorial (2 * n - 1) := by
  rw [← BMWAlgebraB.finrank_eq a x n]
  exact (LinearEquiv.ofBijective (comparison a x n).toLinearMap
    (comparison_bijective a x hn)).finrank_eq.symm

/-- The link with the homomorphism of the source.  In the theorem that the planar algebra BMW
is the tower of Birman–Murakami–Wenzl algebras, the value of a closed string is imposed beside
the relations (i) to (v), and the homomorphism `φ` of the source runs from the algebra of the
planar algebra to the Birman–Murakami–Wenzl algebra, the placed boxes going to the generators
and their inverses.  On at least one string the two presentations have the same algebra, every
tangle going to itself, and under this identification the comparison map is the inverse of
`φ`: it runs the other way, and `φ` takes the image of every element back to the element. -/
theorem comparison_inverse_of_insert_loop (hn : 1 ≤ n)
    (S : Set (Σ j : ℕ, MonoidAlgebra ℂ (TangleB Label false j j)))
    (hS : S = insert ⟨0, MonoidAlgebra.of ℂ _ (TangleB.closeRight (1 : TangleB Label false 1 1)) -
      algebraMap ℂ _ (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1)⟩ (relations a (x : ℂ)))
    (φ : Presented ℂ S n →ₐ[ℂ] BMWAlgebraB ℂ a x n)
    (hφ : ∀ i : Fin (n - 1),
      φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.R n i))) =
          (if (i : ℕ) % 2 = 0 then g a x i else (g a x i)⁻¹ : (BMWAlgebraB ℂ a x n)ˣ) ∧
        φ (Presented.mk ℂ S n (MonoidAlgebra.of ℂ _ (place Label.Q n i))) =
          (if (i : ℕ) % 2 = 0 then (g a x i)⁻¹ else g a x i : (BMWAlgebraB ℂ a x n)ˣ)) :
    ∃ f : Presented ℂ (relations a (x : ℂ)) n ≃ₐ[ℂ] Presented ℂ S n,
      (∀ y, f (Presented.mk ℂ (relations a (x : ℂ)) n y) = Presented.mk ℂ S n y) ∧
        ∀ w, φ (f (comparison a x n w)) = w := by
  have hδ : ((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) / x - 1 = BMWAlgebraB.delta a x := by
    rw [BMWAlgebraB.delta, div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
  have hS' : S = relationsWithLoop a x := by rw [hS, hδ]; rfl
  obtain ⟨f, hf⟩ := Presented.exists_algEquiv_of_relationSpan_eq (K := ℂ)
    (R := relations a (x : ℂ)) (R' := S) (k := n)
    (by rw [hS']; exact (relationSpan_relationsWithLoop hn).symm)
  refine ⟨f, hf, fun w => ?_⟩
  have h : (φ.comp f.toAlgHom).comp (comparison a x n) = AlgHom.id ℂ _ := by
    refine algHom_ext_g a x fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, comparison_g, AlgHom.id_apply]
    show φ (f _) = _
    rw [hf]
    by_cases h : (i : ℕ) % 2 = 0
    · rw [if_pos h, (hφ i).1, if_pos h]
    · rw [if_neg h, (hφ i).2, if_neg h]
  exact AlgHom.congr_fun h w

end bijective

/-! ### Relations of the planar algebra, read off through the map -/

/-- The square of the crossing `R` on two strings: `R R = x (R + a⁻¹ E) - 1`, where `E` is the
cup above the cap. -/
theorem mk_place_R_mul_self :
    Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) *
        Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) =
      (x : ℂ) • (Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) +
        ((a⁻¹ : ℂˣ) : ℂ) • comparison a x 2 (e (n := 2) a x 0)) - 1 := by
  rw [← comparison_two_g, ← map_mul, g_mul_g, map_sub, map_smul, map_add, map_smul, map_one]

/-- The crossing `R` above the cup above the cap untwists with the factor `a⁻¹`. -/
theorem mk_place_R_mul_cupCap :
    Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.R 2 0)) *
        comparison a x 2 (e (n := 2) a x 0) =
      ((a⁻¹ : ℂˣ) : ℂ) • comparison a x 2 (e (n := 2) a x 0) := by
  rw [← comparison_two_g, ← map_mul, g_mul_e, map_smul]

/-- The cup above the cap, squared, is the cup above the cap times the value
`(a + a⁻¹) / x - 1` of a closed string. -/
theorem cupCap_mul_self :
    comparison a x 2 (e (n := 2) a x 0) * comparison a x 2 (e (n := 2) a x 0) =
      (((a : ℂ) + ((a⁻¹ : ℂˣ) : ℂ)) * ((x⁻¹ : ℂˣ) : ℂ) - 1) •
        comparison a x 2 (e (n := 2) a x 0) := by
  rw [← map_mul, e_mul_e, map_smul]
  rfl

/-! ### What fails -/

/-- The comparison map does not send the generator on two strands to the box `Q`: the two
labels are different elements of the planar algebra. -/
theorem comparison_two_g_ne :
    comparison a x 2 (g (n := 2) a x 0) ≠
      Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.Q 2 0)) := by
  intro h
  have h1 := comparison_g_inv a x (n := 2) 0
  rw [show (if ((0 : Fin (2 - 1)) : ℕ) % 2 = 0 then Label.Q else Label.R) = Label.Q from rfl,
    show (((0 : Fin (2 - 1)) : ℕ)) = 0 from rfl, ← h] at h1
  have h2 := (comparison_bijective a x (n := 2) (by norm_num)).1 h1
  have h3 := skein a x (n := 2) 0
  rw [h2] at h3
  have h4 := eq_zero_of_add_smul_g_add_smul_e a x (c₀ := -(x : ℂ)) (c₁ := 2) (c₂ := -(x : ℂ)) (by
    rw [two_smul, h3]
    module)
  exact two_ne_zero h4.2.1

/-- No algebra map sends the generator on two strands to the box `Q`, the other label, unless
`a⁻¹ = a`: with the labels exchanged the untwisting factor would be `a` instead of `a⁻¹`. -/
theorem inv_eq_of_map_g_eq_other_label
    (φ : BMWAlgebraB ℂ a x 2 →ₐ[ℂ] Presented ℂ (relations a (x : ℂ)) 2)
    (hφ : φ (g (n := 2) a x 0) =
      Presented.mk ℂ (relations a (x : ℂ)) 2 (MonoidAlgebra.of ℂ _ (place Label.Q 2 0))) :
    a⁻¹ = a := by
  have h1 := comparison_g_inv a x (n := 2) 0
  rw [show (if ((0 : Fin (2 - 1)) : ℕ) % 2 = 0 then Label.Q else Label.R) = Label.Q from rfl,
    show (((0 : Fin (2 - 1)) : ℕ)) = 0 from rfl, ← hφ] at h1
  have h2 : φ ((g (n := 2) a x 0)⁻¹ : (BMWAlgebraB ℂ a x 2)ˣ) =
      comparison a x 2 (g (n := 2) a x 0) := by
    refine left_inv_eq_right_inv (a := φ (g (n := 2) a x 0)) ?_ ?_
    · rw [← map_mul, Units.inv_mul, map_one]
    · rw [← h1, ← map_mul, Units.inv_mul, map_one]
  have he : φ (e (n := 2) a x 0) = comparison a x 2 (e (n := 2) a x 0) := by
    have hs := congrArg φ (skein a x (n := 2) 0)
    have hc := congrArg (comparison a x 2) (skein a x (n := 2) 0)
    simp only [map_add, map_smul, map_one] at hs hc
    rw [← h1, h2, add_comm, hc] at hs
    exact (add_left_cancel (smul_right_injective _ x.ne_zero hs)).symm
  have hk : ((g (n := 2) a x 0)⁻¹ : (BMWAlgebraB ℂ a x 2)ˣ) * e (n := 2) a x 0 =
      (a : ℂ) • e (n := 2) a x 0 := by
    rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, g_mul_e, smul_smul, Units.mul_inv, one_smul]
  have h4 := congrArg φ (g_mul_e a x (n := 2) 0)
  rw [map_mul, map_smul, he, ← h1, ← map_mul, hk, map_smul] at h4
  refine Units.ext (smul_left_injective ℂ ?_ h4.symm)
  exact fun h => e_ne_zero_two a x
    ((comparison_bijective a x (n := 2) (by norm_num)).1 (h.trans (map_zero _).symm))

/-- The image of the cup–cap generator on two strands is not zero. -/
theorem comparison_e_ne_zero : comparison a x 2 (e (n := 2) a x 0) ≠ 0 := fun h =>
  e_ne_zero_two a x
    ((comparison_bijective a x (n := 2) (by norm_num)).1 (h.trans (map_zero _).symm))

/-- On three strings the two crossings of the planar algebra do not commute. -/
theorem mk_place_not_comm :
    Presented.mk ℂ (relations a (x : ℂ)) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) *
        Presented.mk ℂ (relations a (x : ℂ)) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) ≠
      Presented.mk ℂ (relations a (x : ℂ)) 3 (MonoidAlgebra.of ℂ _ (place Label.Q 3 1)) *
        Presented.mk ℂ (relations a (x : ℂ)) 3 (MonoidAlgebra.of ℂ _ (place Label.R 3 0)) := by
  rw [← comparison_three_g_zero, ← comparison_three_g_one, ← map_mul, ← map_mul]
  exact fun h => g_zero_mul_g_one_ne a x
    ((comparison_bijective a x (n := 3) (by norm_num)).1 h)

/-- On three strings the comparison map separates the two crossing generators: `R` on the first
two strings is not `Q` on the last two. -/
theorem comparison_three_g_ne :
    comparison a x 3 (g (n := 3) a x 0) ≠ comparison a x 3 (g (n := 3) a x 1) := by
  intro h
  have h1 := (comparison_bijective a x (n := 3) (by norm_num)).1 h
  exact g_zero_mul_g_one_ne a x (by rw [h1])

/-! ### No string -/

/-- On no string, where the source has no algebra, the Birman–Murakami–Wenzl algebra consists of
the scalars and the comparison map is the inclusion of the scalars into the closed networks. -/
theorem comparison_zero (y : BMWAlgebraB ℂ a x 0) :
    ∃ c : ℂ, y = algebraMap ℂ _ c ∧ comparison a x 0 y = algebraMap ℂ _ c := by
  obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_le_one a x (Nat.zero_le 1) y
  exact ⟨c, rfl, AlgHom.commutes _ c⟩

end PlanarAlgebraB.BMW.ComparisonSanity
