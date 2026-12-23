import Canon.TensorCat.FRS.InductionBimodule
import Canon.TensorCat.FRS.SimpleBimodule
import Canon.Lemmas.TensorCat.FRS.MatrixPlusField
import Canon.Lemmas.TensorCat.FRS.TrivialBimodule
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Simple

/-!
# Tests for simple bimodules

Over two trivial algebras the simple bimodules are the simple objects.  The matrices as a bimodule
over themselves are simple, as are the columns and the rows over the matrices plus a copy of the
field; the zero bimodule and the latter algebra as a left module over itself are not.
-/

namespace TensorCat.SimpleBimoduleSanity

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

/-- Over two trivial algebras the simple bimodules are the simple objects. -/
theorem isSimple_ofUnit_iff (M : C) : (BimoduleStructure.ofUnit M).IsSimple ↔ Simple M := by
  constructor
  · rintro ⟨hM, hs⟩
    refine ⟨fun {Y} f _ => ⟨fun hf hf0 => hM ((IsZero.iff_id_eq_zero _).2 ?_), fun hf0 => ?_⟩⟩
    · subst hf0
      exact (IsIso.inv_hom_id (0 : Y ⟶ M)).symm.trans comp_zero
    · exact hs Y (BimoduleStructure.ofUnit Y) f (by simp [BimoduleStructure.ofUnit]) (by simp [BimoduleStructure.ofUnit])
        inferInstance hf0
  · intro h
    exact ⟨fun hz => (Simple.mono_isIso_iff_nonzero (𝟙 M)).1 inferInstance
      ((IsZero.iff_id_eq_zero _).1 hz), fun N Q f _ _ _ hf0 => isIso_of_mono_of_nonzero hf0⟩

end General

section FiniteDimensional

open FGModuleCat

attribute [local instance] matPlusFieldMonObj matrixFrobenius

/-- The columns over the product algebra are simple: a non-zero column reaches every column. -/
theorem fstColumn_isSimple : fstColumn.IsSimple := by
  refine ⟨fun hz => ?_, fun N Q f hl _ hm hf => ?_⟩
  · have h := congrArg (fun g => g.hom.hom (Pi.single 0 1 : Fin 2 → ℚ))
      ((IsZero.iff_id_eq_zero _).1 hz)
    simpa using congrFun (show (Pi.single 0 1 : Fin 2 → ℚ) = 0 from h) 0
  · obtain ⟨n, hn⟩ : ∃ n, f.hom.hom n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext hc)))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (show (f.hom.hom n : Fin 2 → ℚ) ≠ 0 from hn)
    refine isIso_of_mono_of_surjective f fun y => ?_
    let x : Fin 2 → ℚ := f.hom.hom n
    let E : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.vecMulVec (show Fin 2 → ℚ from y) (Pi.single j (x j)⁻¹)
    refine ⟨Q.actLeft.hom.hom (((E, 0) : Matrix (Fin 2) (Fin 2) ℚ × ℚ) ⊗ₜ[ℚ] n), ?_⟩
    have h1 : E.mulVec x = f.hom.hom
        (Q.actLeft.hom.hom (((E, 0) : Matrix (Fin 2) (Fin 2) ℚ × ℚ) ⊗ₜ[ℚ] n)) :=
      congrArg (fun g => g.hom.hom (((E, 0) : Matrix (Fin 2) (Fin 2) ℚ × ℚ) ⊗ₜ[ℚ] n)) hl
    refine h1.symm.trans (funext fun i => ?_)
    have hx : x j ≠ 0 := hj
    change ∑ l, (show Fin 2 → ℚ from y) i * (Pi.single j (x j)⁻¹ : Fin 2 → ℚ) l * x l = _
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp),
      Pi.single_eq_same, _root_.mul_assoc, inv_mul_cancel₀ hx, _root_.mul_one]

/-- The rows over the product algebra are simple. -/
theorem fstRow_isSimple : fstRow.IsSimple := by
  refine ⟨fun hz => ?_, fun N Q f _ hr hm hf => ?_⟩
  · have h := congrArg (fun g => g.hom.hom (Pi.single 0 1 : Fin 2 → ℚ))
      ((IsZero.iff_id_eq_zero _).1 hz)
    simpa using congrFun (show (Pi.single 0 1 : Fin 2 → ℚ) = 0 from h) 0
  · obtain ⟨n, hn⟩ : ∃ n, f.hom.hom n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext hc)))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (show (f.hom.hom n : Fin 2 → ℚ) ≠ 0 from hn)
    refine isIso_of_mono_of_surjective f fun y => ?_
    let x : Fin 2 → ℚ := f.hom.hom n
    let E : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.vecMulVec (Pi.single j (x j)⁻¹) (show Fin 2 → ℚ from y)
    refine ⟨Q.actRight.hom.hom (n ⊗ₜ[ℚ] ((E, 0) : Matrix (Fin 2) (Fin 2) ℚ × ℚ)), ?_⟩
    have h1 : Matrix.vecMul x E = f.hom.hom
        (Q.actRight.hom.hom (n ⊗ₜ[ℚ] ((E, 0) : Matrix (Fin 2) (Fin 2) ℚ × ℚ))) :=
      congrArg (fun g => g.hom.hom (n ⊗ₜ[ℚ] ((E, 0) : Matrix (Fin 2) (Fin 2) ℚ × ℚ))) hr
    refine h1.symm.trans (funext fun i => ?_)
    have hx : x j ≠ 0 := hj
    change ∑ l, x l * ((Pi.single j (x j)⁻¹ : Fin 2 → ℚ) l * (show Fin 2 → ℚ from y) i) = _
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp),
      Pi.single_eq_same, ← _root_.mul_assoc, mul_inv_cancel₀ hx, _root_.one_mul]

/-- The matrices as a bimodule over themselves are simple. -/
theorem matrix_isSimple : (BimoduleStructure.self mat).IsSimple := by
  refine ⟨fun hz => ?_, fun N Q f hl hr hm hf => ?_⟩
  · exact one_ne_zero (α := Matrix (Fin 2) (Fin 2) ℚ)
      (congrArg (fun g => g.hom.hom (1 : Matrix (Fin 2) (Fin 2) ℚ))
        ((IsZero.iff_id_eq_zero _).1 hz))
  · obtain ⟨n, hn⟩ : ∃ n, f.hom.hom n ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext hc)))
    let x : Matrix (Fin 2) (Fin 2) ℚ := f.hom.hom n
    obtain ⟨a, b, hab⟩ : ∃ a b, x a b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hn (Matrix.ext hc)
    refine isIso_of_mono_of_surjective f fun y => ?_
    have hp : ∀ i j (t : ℚ), ∃ p, (f.hom.hom p : Matrix (Fin 2) (Fin 2) ℚ) =
        Matrix.single i a t * x * Matrix.single b j 1 := fun i j t =>
      ⟨Q.actRight.hom.hom (Q.actLeft.hom.hom ((Matrix.single i a t) ⊗ₜ[ℚ] n) ⊗ₜ[ℚ]
        (Matrix.single b j (1 : ℚ))), by
        have h1 : Matrix.single i a t * x =
            f.hom.hom (Q.actLeft.hom.hom ((Matrix.single i a t) ⊗ₜ[ℚ] n)) :=
          congrArg (fun g => g.hom.hom ((Matrix.single i a t) ⊗ₜ[ℚ] n)) hl
        rw [h1]
        exact (congrArg (fun g => g.hom.hom (Q.actLeft.hom.hom ((Matrix.single i a t) ⊗ₜ[ℚ] n)
          ⊗ₜ[ℚ] (Matrix.single b j (1 : ℚ)))) hr).symm⟩
    choose p hp using hp
    refine ⟨∑ i, ∑ j, p i j ((show Matrix (Fin 2) (Fin 2) ℚ from y) i j / x a b), ?_⟩
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ => (map_sum f.hom.hom _ _).trans
      (Finset.sum_congr rfl fun j _ => hp i j _)).trans ?_
    conv_rhs => rw [Matrix.matrix_eq_sum_single (show Matrix (Fin 2) (Fin 2) ℚ from y)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.single_mul_mul_single]
    congr 1
    field_simp

/-- The product algebra as a left module over itself is not simple: it has the first factor. -/
theorem selfLeft_not_isSimple : ¬ selfLeft.IsSimple := by
  intro h
  let f : pairs ⟶ matPlusField := FGModuleCat.ofHom ((LinearMap.inl ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ).comp
    ((LinearMap.mk₂ ℚ Matrix.vecMulVec (fun _ _ _ => Matrix.add_vecMulVec ..)
      (fun _ _ _ => Matrix.smul_vecMulVec ..) (fun _ _ _ => Matrix.vecMulVec_add ..)
      (fun _ _ _ => Matrix.vecMulVec_smul ..)).flip (Pi.single 0 1)))
  have hinj : ∀ x y : Fin 2 → ℚ, f.hom.hom x = f.hom.hom y → x = y := fun x y hxy => funext fun i => by
    have h0 : (show Fin 2 → ℚ from x) i * (Pi.single 0 1 : Fin 2 → ℚ) 0 =
        (show Fin 2 → ℚ from y) i * (Pi.single 0 1 : Fin 2 → ℚ) 0 :=
      congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ × ℚ => m.1 i 0) hxy
    simpa using h0
  have hmono : Mono f := ⟨fun g g' hg => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun x => hinj _ _ (congrArg (fun u => u.hom.hom x) hg)))⟩
  have hiso := h.2 pairs fstColumn f
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a v => Prod.ext
      (Matrix.mul_vecMulVec (show Matrix (Fin 2) (Fin 2) ℚ × ℚ from a).1 v (Pi.single 0 1))
      (mul_zero _))))
    (rightUnitor_naturality f) hmono
    (fun h0 => by
      have h1 := congrArg (fun u => u.hom.hom (Pi.single 0 1 : Fin 2 → ℚ)) h0
      have h2 : (Pi.single 0 1 : Fin 2 → ℚ) 0 * (Pi.single 0 1 : Fin 2 → ℚ) 0 = 0 :=
        congrArg (fun m : Matrix (Fin 2) (Fin 2) ℚ × ℚ => m.1 0 0) h1
      simp at h2)
  have h3 := congrArg (fun u => u.hom.hom ((0, 1) : Matrix (Fin 2) (Fin 2) ℚ × ℚ))
    (IsIso.inv_hom_id f)
  exact zero_ne_one (α := ℚ) (congrArg Prod.snd h3)

/-- The zero bimodule is not simple. -/
theorem zero_not_isSimple :
    ¬ (BimoduleStructure.ofUnit (of ℚ (Fin 0 → ℚ))).IsSimple :=
  fun h => h.1 ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext fun _ => funext fun i => i.elim0))))

end FiniteDimensional

end TensorCat.SimpleBimoduleSanity
