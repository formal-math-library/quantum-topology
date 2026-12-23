/-
Tests for the curves of the once-punctured torus in its skein algebra and for the action of the
modular group.
-/
import Canon.Lemmas.Skein.Punctured.Presentation
import Canon.Lemmas.Skein.Punctured.Relator
import Canon.Lemmas.Skein.TorusMulticurve
import Canon.Published2.PuncturedTorusSkein
import Canon.Published2.TorusSkein.ModularAction

/-!
# Tests for the skein algebra of the once-punctured torus

Slopes: opposite pairs have the same class, multiples of a pair are powers, the product of two
curves that cross once is given by the skein relation, and the classes of all pairs, with the powers
of the class of a loop round the puncture, form a basis (`exists_basis`).

The action of `SL(2, ℤ)`: a matrix carries the class of a slope to the class of its image, which
determines its action (`eq_linearAction`), and it fixes the class of a loop round the puncture.
The matrix `-1` acts as the identity, and no matrix other than `1` and `-1` does
(`linearAction_eq_one_iff`).  Filling in the puncture gives the action of `SL(2, ℤ)` on the skein
algebra of the torus (`map_linearAction`).
-/

namespace Published2.PuncturedTorusSkein.Sanity

open scoped Manifold ContDiff
open Skein

variable {o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus} {R : Type*}
  [CommRing R] {A : Rˣ}

/-- The pair `(0, 0)` labels the empty link. -/
theorem slopeClass_zero : slopeClass o R A 0 = 1 := by
  rw [slopeClass, curveClass_puncturedTorusMulticurve]
  simp

/-- Opposite pairs label the same curves. -/
theorem slopeClass_neg (v : ℤ × ℤ) : slopeClass o R A (-v) = slopeClass o R A v := by
  rw [slopeClass, puncturedTorusMulticurve_neg, slopeClass]

/-- A multiple of a pair of coprime integers labels parallel copies of a curve. -/
theorem slopeClass_smul {v : ℤ × ℤ} (hv : IsCoprime v.1 v.2) (n : ℕ) :
    slopeClass o R A ((n : ℤ) • v) = slopeClass o R A v ^ n :=
  curveClass_puncturedTorusMulticurve_smul o R A hv n

/-- **Two curves that cross once.**  For the standard orientation, the product of the classes of two
curves whose slopes have determinant one is the sum of the classes of their two resolutions with the
coefficients `A` and `A⁻¹`. -/
theorem slopeClass_mul (ho : o.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    {v w : ℤ × ℤ} (h : v.1 * w.2 - v.2 * w.1 = 1) :
    slopeClass o R A v * slopeClass o R A w =
      (A : R) • slopeClass o R A (v + w) + ((A⁻¹ : Rˣ) : R) • slopeClass o R A (v - w) :=
  curveClass_puncturedTorusMulticurve_mul_of_det_eq_one o R A ho h

/-- **The basis.**  The products of the powers of the class of a loop round the puncture and of the
classes of the pairs in a half-plane form a basis of the skein algebra. -/
theorem exists_basis : ∃ C : Set Surface.puncturedTorus, Surface.IsPeripheralLoop C ∧
    LinearIndepOn R (fun x : ℕ × ℤ × ℤ => curveClass o R A C ^ x.1 * slopeClass o R A x.2)
      {x | 0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 ≤ x.2.2)} ∧
    Submodule.span R
      (Set.range fun x : ℕ × ℤ × ℤ => curveClass o R A C ^ x.1 * slopeClass o R A x.2) = ⊤ := by
  obtain ⟨C, hC, -, h1, h2⟩ := exists_isPeripheralLoop_basis_puncturedTorusMulticurve o R A
  exact ⟨C, hC, h1, h2⟩

/-- Only opposite pairs have the same class. -/
theorem eq_or_eq_neg_of_slopeClass_eq [Nontrivial R] {v w : ℤ × ℤ}
    (h : slopeClass o R A v = slopeClass o R A w) : v = w ∨ v = -w := by
  obtain ⟨C, -, hli, -⟩ := exists_basis (o := o) (R := R) (A := A)
  have key : ∀ u : ℤ × ℤ, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (0 < (ε • u).1 ∨ ((ε • u).1 = 0 ∧ 0 ≤ (ε • u).2)) ∧
      slopeClass o R A (ε • u) = slopeClass o R A u := by
    intro u
    by_cases hu : 0 < u.1 ∨ (u.1 = 0 ∧ 0 ≤ u.2)
    · exact ⟨1, Or.inl rfl, by simpa using hu, by rw [one_smul]⟩
    · refine ⟨-1, Or.inr rfl, ?_, by rw [neg_one_smul, slopeClass_neg]⟩
      simp only [neg_smul, one_smul, Prod.fst_neg, Prod.snd_neg]
      omega
  obtain ⟨a, ha, hav, hva⟩ := key v
  obtain ⟨b, hb, hbw, hwb⟩ := key w
  have h1 := hli.injOn (x₁ := (0, a • v)) (x₂ := (0, b • w)) hav hbw
    (congrArg (curveClass o R A C ^ 0 * ·) (hva.trans (h.trans hwb.symm)))
  have h2 : a • v = b • w := congrArg Prod.snd h1
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl (by simpa only [one_smul] using h2)
  · exact Or.inr (by simpa only [one_smul, neg_one_smul] using h2)
  · exact Or.inr (neg_eq_iff_eq_neg.1 (by simpa only [one_smul, neg_one_smul] using h2))
  · exact Or.inl (neg_injective (by simpa only [neg_one_smul] using h2))

/-- The classes of the pairs of integers generate the skein algebra. -/
theorem adjoin_range_slopeClass : Algebra.adjoin R (Set.range (slopeClass o R A)) = ⊤ := by
  obtain ⟨ε, c, hε, h1, h2⟩ := Punctured.exists_sign_unit_slopeClass_relations o R A
  have h := Punctured.adjoin_slopeClass_eq_top o R A (u := (1, 0)) (v := (0, 1)) hε h1 (by norm_num)
    (h2 _ _ (by norm_num))
  rw [eq_top_iff, ← h]
  have key : ∀ v : ℤ × ℤ, IsCoprime v.1 v.2 →
      Punctured.slopeClass o R A v ∈ Set.range (slopeClass o R A) := fun v hv =>
    ⟨v, curveClass_puncturedTorusMulticurve_of_isCoprime o R A hv⟩
  refine Algebra.adjoin_mono ?_
  rintro _ (rfl | rfl | rfl)
  · exact key _ isCoprime_one_left
  · exact key _ isCoprime_one_right
  · exact key _ (by simpa using isCoprime_one_left)

/-- Filling in the puncture carries the class of a pair to the class of the curves of the torus with
the same label. -/
theorem map_slopeClass {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o.Preserves o' (Subtype.val : Surface.puncturedTorus → Circle × Circle)) (v : ℤ × ℤ) :
    SkeinAlgebra.map contMDiff_subtype_val Subtype.val_injective ho R A (slopeClass o R A v) =
      curveClass o' R A (torusMulticurve v) :=
  map_curveClass_puncturedTorusMulticurve o R A ho v

/-- **The action on slopes.**  A matrix carries the class of a pair of integers to the class of its
image under the matrix. -/
theorem linearAction_slopeClass (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℤ × ℤ) :
    linearAction o R A M (slopeClass o R A v) =
      slopeClass o R A (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) := by
  by_cases hv : v = 0
  · subst hv
    have h : slopeClass o R A (0, 0) = 1 := slopeClass_zero
    simp [slopeClass_zero, h]
  obtain ⟨-, hco, h1, h2⟩ := gcd_pos_and_isCoprime_div_gcd hv
  obtain ⟨n, w, hw, rfl⟩ : ∃ (n : ℕ) (w : ℤ × ℤ), IsCoprime w.1 w.2 ∧ v = (n : ℤ) • w :=
    ⟨Int.gcd v.1 v.2, (_, _), hco, Prod.ext h1.symm h2.symm⟩
  have hM := (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.det_coe
  have key : linearAction o R A M (slopeClass o R A w) =
      slopeClass o R A (M 0 0 * w.1 + M 0 1 * w.2, M 1 0 * w.1 + M 1 1 * w.2) := by
    unfold slopeClass
    rw [curveClass_puncturedTorusMulticurve_of_isCoprime o R A hw,
      curveClass_puncturedTorusMulticurve_of_isCoprime o R A (Punctured.isCoprime_linLift hM hw)]
    exact Punctured.linAlgEquiv_slopeClass o R A hM hw
  rw [slopeClass_smul hw, map_pow, key, ← slopeClass_smul (Punctured.isCoprime_linLift hM hw)]
  congr 1
  ext <;> simp <;> ring

/-- **The action on slopes determines the action**: the only homomorphism of algebras that moves the
classes of all pairs of integers by the matrix `M` is the action of `M`. -/
theorem eq_linearAction (M : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (F : SkeinAlgebra o R A →ₐ[R] SkeinAlgebra o R A)
    (h : ∀ v : ℤ × ℤ, F (slopeClass o R A v) =
      slopeClass o R A (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2)) :
    F = (linearAction o R A M).toAlgHom :=
  AlgHom.ext_of_adjoin_eq_top adjoin_range_slopeClass <| by
    rintro _ ⟨v, rfl⟩
    exact (h v).trans (linearAction_slopeClass M v).symm

/-- **The loop round the puncture is fixed.**  There is a loop round the puncture whose class every
matrix fixes. -/
theorem linearAction_peripheral : ∃ C : Set Surface.puncturedTorus, Surface.IsPeripheralLoop C ∧
    ∀ M, linearAction o R A M (curveClass o R A C) = curveClass o R A C :=
  ⟨_, Punctured.isPeripheralLoop_pSet_punctureLoop, fun _ =>
    Punctured.linAlgEquiv_punctureClass o R A _⟩

/-- **Link with the closed torus.**  Filling in the puncture carries the action of `SL(2, ℤ)` to its
action on the skein algebra of the torus. -/
theorem map_linearAction (ho : o.Preserves Surface.torusOrientation
      (Subtype.val : Surface.puncturedTorus → Circle × Circle))
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : SkeinAlgebra o R A) :
    SkeinAlgebra.map contMDiff_subtype_val Subtype.val_injective ho R A (linearAction o R A M x) =
      TorusSkein.modularAction R A M
        (SkeinAlgebra.map contMDiff_subtype_val Subtype.val_injective ho R A x) := by
  have hM := (Matrix.det_fin_two (M : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans M.det_coe
  have hp : Surface.torusOrientation.Preserves Surface.torusOrientation
      (Manifold3.torusAutomorphism M) := Surface.preserves_torusOrientation_linMap (by linarith)
  exact (LinearMap.congr_fun (SkeinModule.map_prodMap_id_comp contMDiff_subtype_val
    Subtype.val_injective ho (Punctured.linDiffeomorph hM).contMDiff
    (Punctured.linDiffeomorph hM).injective (Punctured.linDiffeomorph_preserves o _)) x).symm.trans
    (LinearMap.congr_fun (SkeinModule.map_prodMap_id_comp
      (Manifold3.torusAutomorphism M).contMDiff (Manifold3.torusAutomorphism M).injective hp
      contMDiff_subtype_val Subtype.val_injective ho) x)

/-- **The action of `-1`.**  A matrix acts as the identity exactly when it is `1` or `-1`. -/
theorem linearAction_eq_one_iff [Nontrivial R] (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    linearAction o R A M = 1 ↔ M = 1 ∨ M = -1 := by
  constructor
  · intro h
    have key : ∀ v : ℤ × ℤ,
        (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) = v ∨
          (M 0 0 * v.1 + M 0 1 * v.2, M 1 0 * v.1 + M 1 1 * v.2) = -v := fun v =>
      eq_or_eq_neg_of_slopeClass_eq (o := o) (R := R) (A := A)
        (by rw [← linearAction_slopeClass, h, AlgEquiv.one_apply])
    have h1 := key (1, 0)
    have h2 := key (0, 1)
    have h3 := key (1, 1)
    simp only [mul_one, mul_zero, add_zero, zero_add, Prod.mk.injEq, Prod.neg_mk, neg_zero]
      at h1 h2 h3
    rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1, h1', h2, h2'] at h3 <;> norm_num at h3
    · exact Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [*])
    · exact Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [*])
  · rintro (rfl | rfl)
    · exact map_one _
    · refine AlgEquiv.ext fun x => ?_
      have hx : x ∈ Algebra.adjoin R (Set.range (slopeClass o R A)) := by
        rw [adjoin_range_slopeClass]
        exact Algebra.mem_top
      refine AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top
        (φ₁ := (linearAction o R A (-1)).toAlgHom) (φ₂ := AlgHom.id R _)
        adjoin_range_slopeClass ?_) x
      rintro _ ⟨v, rfl⟩
      have h := linearAction_slopeClass (o := o) (R := R) (A := A) (-1) v
      have hv : (-v.1, -v.2) = -v := rfl
      simpa [hv, slopeClass_neg] using h

end Published2.PuncturedTorusSkein.Sanity
