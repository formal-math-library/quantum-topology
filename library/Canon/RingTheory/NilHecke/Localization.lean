/-
Divided differences on localisations of polynomial rings.
-/
import Canon.RingTheory.NilHecke.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.Defs

/-!
# Demazure operators on localisations

Let `M` be a multiplicative set of polynomials in `X₀, …, Xₙ` over a domain that the exchange `sᵢ`
of `Xᵢ` and `Xᵢ₊₁` maps into itself, for instance the monomials.  Then `sᵢ` extends to the
localisation at `M`, where `f - sᵢ f` is still divisible by `Xᵢ₊₁ - Xᵢ`, in exactly one way.
-/

noncomputable section

open Equiv

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ} (i : Fin n)
  {M : Submonoid (MvPolynomial (Fin (n + 1)) R)} (A : Type*) [CommRing A]
  [Algebra (MvPolynomial (Fin (n + 1)) R) A] [IsLocalization M A]
  (hM : ∀ p ∈ M, rename (Perm.coxeterGen n i) p ∈ M)

/-- The exchange of `Xᵢ` and `Xᵢ₊₁`, extended to a localisation at a multiplicative set that it
maps into itself. -/
def localizationSwap : A →+* A :=
  IsLocalization.map A (rename (R := R) (Perm.coxeterGen n i)).toRingHom
    (show M ≤ M.comap (rename (R := R) (Perm.coxeterGen n i)).toRingHom from hM)

theorem localizationSwap_algebraMap (p : MvPolynomial (Fin (n + 1)) R) :
    localizationSwap i A hM (algebraMap _ A p) =
      algebraMap _ A (rename (Perm.coxeterGen n i) p) :=
  IsLocalization.map_eq _ _

variable [IsDomain R]

/-- In the localisation, `f - sᵢ f` is the product of `Xᵢ₊₁ - Xᵢ` with exactly one element. -/
theorem existsUnique_mul_eq_sub_localizationSwap (f : A) :
    ∃! g, algebraMap (MvPolynomial (Fin (n + 1)) R) A (X i.succ - X i.castSucc) * g =
      f - localizationSwap i A hM f := by
  let φ := algebraMap (MvPolynomial (Fin (n + 1)) R) A
  let d : MvPolynomial (Fin (n + 1)) R := X i.succ - X i.castSucc
  have hd : d ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne (Fin.castSucc_lt_succ (i := i)).ne')
  have hreg : ∀ g : A, φ d * g = 0 → g = 0 := by
    intro g hg
    obtain ⟨⟨p, m⟩, hp⟩ := IsLocalization.surj M g
    have h0 : φ (d * p) = φ 0 := by
      rw [map_mul, map_zero, ← hp, ← mul_assoc, hg, zero_mul]
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := M) h0
    rcases mul_eq_zero.1 (hc.trans (mul_zero _)) with h | h
    · have h1 : φ (c : MvPolynomial (Fin (n + 1)) R) * g = 0 := by
        rw [h, map_zero, zero_mul]
      exact (IsLocalization.map_units A c).mul_right_eq_zero.1 h1
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hd
      · have h1 : g * φ (m : MvPolynomial (Fin (n + 1)) R) = 0 := by
          rw [hp, h, map_zero]
        exact (IsLocalization.map_units A m).mul_left_eq_zero.1 h1
  obtain ⟨⟨p, m⟩, hp⟩ := IsLocalization.surj M f
  have hs : rename (Perm.coxeterGen n i) (rename (Perm.coxeterGen n i) (m : MvPolynomial _ R)) =
      m := by
    rw [rename_rename, show (⇑(Perm.coxeterGen n i) ∘ ⇑(Perm.coxeterGen n i)) = id from
      funext fun x => swap_apply_self i.castSucc i.succ x, rename_id_apply]
  obtain ⟨Q, hQ⟩ := exists_mul_eq_sub_rename_coxeterGen R i
    (p * rename (Perm.coxeterGen n i) (m : MvPolynomial _ R))
  let u : MvPolynomial (Fin (n + 1)) R := m * rename (Perm.coxeterGen n i) (m : MvPolynomial _ R)
  have hu : u ∈ M := M.mul_mem m.2 (hM _ m.2)
  have hp' : f * φ (m : MvPolynomial (Fin (n + 1)) R) = φ p := hp
  have hsw : localizationSwap i A hM f * φ (rename (Perm.coxeterGen n i)
      (m : MvPolynomial _ R)) = φ (rename (Perm.coxeterGen n i) p) := by
    rw [← localizationSwap_algebraMap i A hM, ← localizationSwap_algebraMap i A hM, ← map_mul,
      hp']
  have hu' : IsUnit (φ u) := IsLocalization.map_units A (⟨u, hu⟩ : M)
  refine ⟨φ Q * ↑hu'.unit⁻¹, ?_, fun g hg => ?_⟩
  · refine hu'.mul_right_cancel ?_
    show φ d * (φ Q * ↑hu'.unit⁻¹) * φ u = (f - localizationSwap i A hM f) * φ u
    rw [← mul_assoc, mul_assoc, hu'.val_inv_mul, mul_one, ← map_mul φ, hQ,
      map_mul (rename _), hs, map_sub, map_mul, map_mul, map_mul]
    linear_combination φ (m : MvPolynomial _ R) * hsw -
      φ (rename (Perm.coxeterGen n i) (m : MvPolynomial _ R)) * hp'
  · rw [← sub_eq_zero]
    refine hreg _ ?_
    show φ d * (g - φ Q * ↑hu'.unit⁻¹) = 0
    rw [mul_sub, hg, sub_eq_zero]
    refine hu'.mul_right_cancel ?_
    rw [← mul_assoc, mul_assoc, hu'.val_inv_mul, mul_one, ← map_mul φ, hQ,
      map_mul (rename _), hs, map_sub, map_mul, map_mul, map_mul]
    linear_combination φ (rename (Perm.coxeterGen n i) (m : MvPolynomial _ R)) * hp' -
      φ (m : MvPolynomial _ R) * hsw

variable [Algebra R A] [IsScalarTower R (MvPolynomial (Fin (n + 1)) R) A]

/-- The Demazure operator `∂ᵢ f = (f - sᵢ f) / (Xᵢ₊₁ - Xᵢ)` on a localisation `A` of the
polynomials in `X₀, …, Xₙ` over a domain `R`, at a multiplicative set `M` that `sᵢ` maps into
itself: the `R`-linear map that sends `f` to the one `g` with `(Xᵢ₊₁ - Xᵢ) g = f - sᵢ f`.  On
Laurent polynomials, the localisation at the monomials, it is the operator of the same formula.

See more: rouquier-2-kac-moody p.19
See more: rouquier-2-kac-moody p.19
Convention: the variables are numbered from `0`, the integers are replaced by any domain, and `M` need only be stable under `sᵢ`; on polynomials, `M = {1}`, it is `MvPolynomial.demazure`. -/
def demazureLocalization : Module.End R A where
  toFun f := Classical.choose (show ∃ g : A,
      algebraMap (MvPolynomial (Fin (n + 1)) R) A (X i.succ - X i.castSucc) * g =
        f - localizationSwap i A hM f from
    (existsUnique_mul_eq_sub_localizationSwap i A hM f).exists)
  map_add' f g := by
    refine (existsUnique_mul_eq_sub_localizationSwap i A hM (f + g)).unique
      (existsUnique_mul_eq_sub_localizationSwap i A hM (f + g)).exists.choose_spec ?_
    rw [mul_add, (existsUnique_mul_eq_sub_localizationSwap i A hM f).exists.choose_spec,
      (existsUnique_mul_eq_sub_localizationSwap i A hM g).exists.choose_spec, map_add,
      add_sub_add_comm]
  map_smul' r f := by
    refine (existsUnique_mul_eq_sub_localizationSwap i A hM (r • f)).unique
      (existsUnique_mul_eq_sub_localizationSwap i A hM (r • f)).exists.choose_spec ?_
    have hr : algebraMap R A r = algebraMap _ A (C r : MvPolynomial (Fin (n + 1)) R) := by
      rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (n + 1)) R) A]
      rfl
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, mul_left_comm,
      (existsUnique_mul_eq_sub_localizationSwap i A hM f).exists.choose_spec, map_mul, hr,
      localizationSwap_algebraMap, rename_C, mul_sub]

/-- The defining equation of the Demazure operator on a localisation. -/
theorem mul_demazureLocalization (f : A) :
    algebraMap (MvPolynomial (Fin (n + 1)) R) A (X i.succ - X i.castSucc) *
      demazureLocalization i A hM f = f - localizationSwap i A hM f :=
  (existsUnique_mul_eq_sub_localizationSwap i A hM f).exists.choose_spec

end MvPolynomial
