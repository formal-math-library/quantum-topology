import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourNullSkein
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Handle.Operators
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.TorusWord
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The word of twists in the handles moves operators at large levels

At large odd `r` the operators of the two curves of a torus round the first handle, acting on the
common eigenspace of the colour `r - 5` of the loop round it, form a pair that no power of the
word of the twists fixes: no curve has the eigenvalue `-2`, as `S_{r-1}` kills its operator.

## Main results

* `Canon.QuantumRep.eq_zero_of_apply_puncturedClass_eq_neg_two`: no eigenvalue `-2`;
* `Canon.QuantumRep.exists_forall_moves_of_embedding`: the powers of the word move an operator.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set

namespace Canon.QuantumRep

open TwistMonodromy HandlebodyProfile RegularFunction StandardSurface Skein.Torus

variable {g : ℕ} {e : punctured → Surface g}

/-- At a `4r`-th root of unity with `A⁴ ≠ 1` the operator of a curve of an embedded punctured torus
has no eigenvalue `-2`. -/
theorem eq_zero_of_apply_puncturedClass_eq_neg_two {A : ℂˣ} {r : ℕ} (hr : 1 ≤ r)
    (hA : A ^ (4 * r) = 1) (hA4 : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0)
    (he : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) e)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) {u : bhmvStateSpace ℂ A [g]}
    (hu : bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
      (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A γ)) u = (-2 : ℂ) • u) :
    u = 0 := by
  have hreg : ∀ x : ℂ,
      (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0 → x = 0 := fun x hx => by
    refine (mul_eq_zero.1 hx).resolve_left fun h => hA4 ?_
    simpa [zpow_neg, zpow_two, pow_two, Units.val_inv_eq_inv_val] using h
  have hrr : ∀ x : ℂ, (r : ℂ) * x = 0 → x = 0 := fun x hx =>
    (mul_eq_zero.1 hx).resolve_left (by exact_mod_cast (by omega : r ≠ 0))
  have hnull := (mem_nullSkeinIdeal _ ℂ A).1
    (aeval_flatLift_mem_nullSkeinIdeal (o := puncturedOrientation) hreg hr hA hrr γ)
    (StandardCollar.surface g) [g] _ (StandardCollar.isBoundaryCollar g) e he hei heo
  have h : Polynomial.aeval (((bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)).comp
      (SkeinAlgebra.inducedMap ℂ A he hei heo)) (puncturedClass A γ))
      (Polynomial.Chebyshev.S ℂ ((r : ℤ) - 1)) u = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact LinearMap.congr_fun hnull u
  rw [AlgHom.comp_apply, Module.End.aeval_apply_of_mem_apply_eq_smul hu, smul_eq_zero,
    Polynomial.Chebyshev.S_eval_neg_two] at h
  refine h.resolve_left (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) ?_)
  push_cast
  simpa using (show (r : ℂ) ≠ 0 by exact_mod_cast (by omega : r ≠ 0))

/-- For a torus round the first handle and large odd `r`, every power of the word of twists in the
handles moves an operator that comes from the punctured surface, once the torus has a common
eigenvector at the colours `r - 5` and `(r - 5) / 2`. -/
theorem exists_forall_moves_of_embedding (hg : 0 < g) (k : ℕ → ℤ) (hk : 0 < k 0) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      ∀ (e : punctured → Surface g) (he : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ e)
        (hei : Injective e)
        (heo : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) e),
        (∀ z, incl (e z) 1 < 2) →
        (∀ j (hj : j < g), j ≠ 0 → ∀ n, ∀ z, handleTwists g hj n (e z) = e z) →
      ∀ p : SkeinAlgebra (StandardCollar.orientation g) ℂ A ×
          SkeinAlgebra (StandardCollar.orientation g) ℂ A,
        p = (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₁),
          SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₂)) →
        ((∀ h h', Prod.map (diffeoMap A (twist g Nat.zero_lt_one hg 1) h)
            (diffeoMap A (twist g Nat.zero_lt_one hg 1) h) p = turnFirst A p ∧
          Prod.map (diffeoMap A (arcTwist g false hg (-1)) h')
            (diffeoMap A (arcTwist g false hg (-1)) h') p = turnSecond A p) ∨
        ∀ h h', Prod.map (diffeoMap A (twist g Nat.zero_lt_one hg 1) h)
            (diffeoMap A (twist g Nat.zero_lt_one hg 1) h) p = turnSecond A p ∧
          Prod.map (diffeoMap A (arcTwist g false hg (-1)) h')
            (diffeoMap A (arcTwist g false hg (-1)) h') p = turnFirst A p) →
        ∀ v : bhmvStateSpace ℂ A [g], v ≠ 0 →
        bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
            (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A boundaryLoop)) v =
          (-(((A : ℂ) ^ 2) ^ 4 + (((A : ℂ) ^ 2) ^ 4)⁻¹)) • v →
        (bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) p.1 v =
            ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3) • v ∨
          bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) p.2 v =
            ((A : ℂ) ^ 3 + (↑A⁻¹ : ℂ) ^ 3) • v) →
        ∀ (P : Finset (Surface g)), (∀ q ∈ P, 2 ≤ incl q 1) →
        ∀ f : markedDiffeomorphismGroup (StandardCollar.orientation g) (∅ : Set (Surface g)),
          ⇑(f : Surface g ≃ₜ Surface g) = handleWord g k g → ∀ N : ℕ, 0 < N →
          ∃ x ∈ range (fillOperator (StandardCollar.orientation g) ℂ A (P := P)),
            (quantumRepresentation (StandardCollar.orientation g) ℂ A
              (MappingClassGroup.mk _ ∅ f) ^ N) x ≠ x := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k 0 = m := ⟨(k 0).toNat, (Int.toNat_of_nonneg hk.le).symm⟩
  obtain ⟨r₀, h₀⟩ := exists_forall_turn_iterate_ne m (by omega)
  refine ⟨max r₀ 3, fun r hr hodd A hA e he hei heo hrange hother p hp htwist v hv hμ hlam P hP f hf N hN => ?_⟩
  have hr3 : 3 ≤ r := le_of_max_le_right hr
  have h4 : (A : ℂ) ^ 4 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by norm_num)
      (hA.dvd_of_pow_eq_one 4 (Units.ext (by simpa using h)))
    omega
  have hd := sub_inv_sq_ne_zero h4
  have hA4r : A ^ (4 * r) = 1 := by
    rw [show 4 * r = 2 * r * 2 by ring, pow_mul, hA.pow_eq_one, one_pow]
  refine exists_moves_of_handleWord hg hd he hei heo hrange hother k (n := 2 * m)
    (by rw [hm]; push_cast; ring) hp htwist hv hμ hlam
    (fun U a b w ha hb hab hw hor N hN => ?_) P hP f hf N hN
  refine h₀ r (le_of_max_le_left hr) hodd A hA U a b hab ?_ N hN
  subst hp
  rcases hor with h | h
  · exact ⟨a, .inl rfl, fun u hu => Subtype.ext (eq_zero_of_apply_puncturedClass_eq_neg_two
      (by omega) hA4r hd he hei heo x₁ ((ha u).symm.trans (congrArg Subtype.val hu))), w, hw, h⟩
  · exact ⟨b, .inr rfl, fun u hu => Subtype.ext (eq_zero_of_apply_puncturedClass_eq_neg_two
      (by omega) hA4r hd he hei heo x₂ ((hb u).symm.trans (congrArg Subtype.val hu))), w, hw, h⟩

end Canon.QuantumRep

end
