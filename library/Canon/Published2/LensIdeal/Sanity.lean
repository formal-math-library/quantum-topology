import Canon.Lemmas.FurtherNotions.LensSkein.TensorFormula
import Canon.Published2.LensIdeal
import Canon.Skein.LensSpace.Gluing

/-!
# Tests for the relations of a lens space in the skein algebra of the torus

* The relations: the curves `(0, 1)` and `(p, q)` of the torus, which bound discs in the two solid
  tori, act on the empty link as trivial circles, and the curves `(1, 1)` and `(a + p, b + q)` are
  the longitudes with one twist.
* The quotient is the skein module of the lens space, and it is the tensor product of Frohman and
  Gelca; its dimension for a generic parameter is that of Hoste and Przytycki.
* The empty link is not a relation.
-/

namespace Published2.LensIdealTest

open LensIdeal FurtherNotions Skein QuantumTorus TensorProduct
open scoped Manifold

variable (R : Type*) [CommRing R] (A : Rˣ) {a b p q : ℤ} (h : a * q - b * p = -1)

include h in
/-- The image of the kernel under the gluing map is the kernel of the map to the first solid torus,
in the coordinates of the second. -/
theorem map_ker_solidTorusPush :
    (LinearMap.ker (solidTorusPush R A)).map (skeinFlip R A a p b q) =
      LinearMap.ker (solidTorusPush R A ∘ₗ skeinFlip R A (-q) p b (-a)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, map_torusFlip_map_torusFlip R A h]
    exact hy
  · intro hx
    have e := map_torusFlip_map_torusFlip R A (det_inverse h) x
    rw [neg_neg, neg_neg] at e
    exact ⟨_, hx, e⟩

/-- Property.  The skein algebra of the torus is mapped onto the skein module of the lens space, and
the kernel consists of the relations: the quotient is the skein module of the lens space. -/
theorem surjective_and_ker_eq :
    Function.Surjective (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (GluedLensSpace.orientation h) R A (GluedLensSpace.second h ∘ Lens.shell)) ∧
    LinearMap.ker (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (GluedLensSpace.orientation h) R A (GluedLensSpace.second h ∘ Lens.shell)) =
        lensIdeal R A h := by
  obtain ⟨h1, h2⟩ := (GluedLensSpace.isTorusGluing h).symm.surjective_and_ker_map_shell R A
    (by simp)
  exact ⟨h1, h2.trans (congrArg _ (map_ker_solidTorusPush R A h).symm)⟩

/-- The relation of the meridian of the solid torus. -/
theorem meridian_mem_ker :
    torusThreaded R A (0, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ∈
      LinearMap.ker (solidTorusPush R A) := by
  refine (Lens.map_shell_eq_zero_iff R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A) _).2 ?_
  rw [map_add, torusIdentification_torusThreaded, AlgEquiv.commutes]
  exact Submodule.subset_span (by simp)

/-- The relation of the longitude with one twist of the solid torus. -/
theorem twist_mem_ker :
    torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) ^ 3 • torusThreaded R A (1, 0) ∈
      LinearMap.ker (solidTorusPush R A) := by
  refine (Lens.map_shell_eq_zero_iff R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A) _).2 ?_
  rw [map_add, map_smul, torusIdentification_torusThreaded, torusIdentification_torusThreaded]
  exact Submodule.subset_span (by simp)

/-- Value.  In the second solid torus the curve `(0, 1)` bounds a disc, and the curve `(1, 1)` is
the longitude `(1, 0)` with one twist. -/
theorem meridian_and_twist_mem :
    torusThreaded R A (0, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ∈ lensIdeal R A h ∧
    torusThreaded R A (1, 1) + ((A⁻¹ : Rˣ) : R) ^ 3 • torusThreaded R A (1, 0) ∈ lensIdeal R A h :=
  ⟨Submodule.mem_sup_left (meridian_mem_ker R A), Submodule.mem_sup_left (twist_mem_ker R A)⟩

/-- Value.  In the first solid torus the curve `(p, q)` bounds a disc, and the curve
`(a + p, b + q)` is the longitude `(a, b)` with one twist. -/
theorem glued_meridian_and_twist_mem :
    torusThreaded R A (p, q) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) ∈ lensIdeal R A h ∧
    torusThreaded R A (a + p, b + q) + ((A⁻¹ : Rˣ) : R) ^ 3 • torusThreaded R A (a, b) ∈
      lensIdeal R A h := by
  refine ⟨Submodule.mem_sup_right ⟨_, meridian_mem_ker R A, ?_⟩,
    Submodule.mem_sup_right ⟨_, twist_mem_ker R A, ?_⟩⟩
  · change skeinFlip R A a p b q _ = _
    rw [map_add, map_torusFlip_torusThreaded R A h, map_torusFlip_algebraMap R A h]
    simp
  · change skeinFlip R A a p b q _ = _
    rw [map_add, map_smul, map_torusFlip_torusThreaded R A h, map_torusFlip_torusThreaded R A h]
    simp

/-- Value.  In the three-sphere, glued by the matrix `(0 1; 1 0)`, the longitude of one solid torus
bounds a disc in the other. -/
theorem longitude_mem_sphere :
    torusThreaded ℚ (Units.mk0 2 two_ne_zero) (1, 0) + algebraMap ℚ _ (17 / 4) ∈
      lensIdeal ℚ (Units.mk0 2 two_ne_zero) (a := 0) (b := 1) (p := 1) (q := 0) (by norm_num) := by
  have h := (glued_meridian_and_twist_mem ℚ (Units.mk0 2 two_ne_zero) (a := 0) (b := 1) (p := 1)
    (q := 0) (by norm_num)).1
  have e : ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ) ^ 2 +
      (((Units.mk0 2 two_ne_zero : ℚˣ)⁻¹ : ℚˣ) : ℚ) ^ 2 = 17 / 4 := by norm_num
  rwa [e] at h

/-- Property.  The quotient by the relations is the tensor product of the skein modules of the two
solid tori over the skein algebra of the torus: a skein element `x` of the torus goes to `1 ⊗ x`. -/
theorem exists_equiv_lensSkein :
    ∃ e : LensSkein R A a b p q ≃ₗ[R]
        SkeinAlgebra Surface.torusOrientation R A ⧸ lensIdeal R A h,
      ∀ x, e (LensSkein.mk R A a b p q
        (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A x))) =
          Submodule.Quotient.mk x := by
  refine exists_lensSkein_linearEquiv_of_torus R A (torusIdentification R A)
    (torusIdentification_torusThreaded R A) h (lensIdeal R A h).mkQ
    (Submodule.mkQ_surjective _) (solidTorusPush R A)
    (Lens.map_shell_eq_zero_iff R A _ (torusIdentification_torusThreaded R A))
    (skeinFlip R A (-q) p b (-a)) (map_torusFlip_one R A (det_inverse h))
    (map_torusFlip_torusThreaded R A (det_inverse h)) ?_
  rw [Submodule.ker_mkQ, ← map_ker_solidTorusPush R A h]
  rfl

/-- Value.  For a generic parameter of a field the quotient has dimension `⌊p / 2⌋ + 1`, which is
the theorem of Hoste and Przytycki. -/
theorem finrank_quotient {F : Type*} [Field F] (A : Fˣ) {n : ℕ} (hn : 0 < n)
    (h : a * q - b * n = -1) (h2 : (2 : F) ≠ 0)
    (hA : ∀ m : ℕ, 0 < m → m ≤ n → (A : F) ^ (4 * m) ≠ 1) :
    Module.finrank F (SkeinAlgebra Surface.torusOrientation F A ⧸ lensIdeal F A h) = n / 2 + 1 := by
  obtain ⟨e, -⟩ := exists_equiv_lensSkein F A h
  rw [← e.finrank_eq, finrank_lensSkein A a b q n hn h h2 hA]

/-- Non-example.  The empty link is not a relation of the three-sphere `L(1, 0)`, for the parameter
`2` over the rational numbers. -/
theorem one_notMem_lensIdeal :
    (1 : SkeinAlgebra Surface.torusOrientation ℚ (Units.mk0 2 two_ne_zero)) ∉
      lensIdeal ℚ (Units.mk0 2 two_ne_zero) (a := 0) (b := 1) (p := 1) (q := 0) (by norm_num) := by
  intro h1
  obtain ⟨e, he⟩ := exists_equiv_lensSkein ℚ (Units.mk0 2 two_ne_zero) (a := 0) (b := 1) (p := 1)
    (q := 0) (by norm_num)
  have h2 := he 1
  rw [(Submodule.Quotient.mk_eq_zero _).2 h1, map_eq_zero_iff e e.injective,
    show torusIdentification ℚ (Units.mk0 2 two_ne_zero) 1 = 1 from map_one _] at h2
  have h3 := lens_span_corePow ℚ (Units.mk0 2 two_ne_zero) 0 1 0 1 one_pos (by norm_num)
  have h4 := finrank_lensSkein (F := ℚ) (Units.mk0 2 two_ne_zero) 0 1 0 (n := 1) one_pos
    (by norm_num) two_ne_zero (fun m hm hm' => by
      obtain rfl : m = 1 := by omega
      norm_num)
  have h5 : ∀ k : Fin (1 / 2 + 1), LensSkein.corePow ℚ (Units.mk0 2 two_ne_zero) 0 1 (1 : ℕ) 0 k = 0 := by
    intro k
    rw [Fin.fin_one_eq_zero k, corePow_eq_lensClass, Fin.val_zero, pow_zero]
    exact h2
  simp only [h5, Set.range_const, Submodule.span_zero_singleton] at h3
  rw [← finrank_top, ← h3, finrank_bot] at h4
  omega

end Published2.LensIdealTest
