/-
Tests for the abelianisation of the group of a torus knot.
-/
import Canon.Lemmas.Links3.Knot.TrefoilModular
import Canon.Published.KnotGroup.TorusAbelianization
import Canon.Skein.CharacterVariety.TorusKnot
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RingTheory.Coprime.Basic

/-!
# Tests for the abelianisation of a torus knot group

The values on the two generators and on the element `a ^ p = b ^ q`. The homomorphism is onto
exactly when `p` and `q` are coprime, and then it is the abelianisation: every homomorphism to a
commutative group factors through it in exactly one way, and its kernel is the commutator subgroup.
For the knot `T(2, 2n + 1)` the meridian goes to the generator `t`, and the longitude to `1`. For
`p = q = 2` it is not the abelianisation.
-/

namespace Published.KnotGroup

namespace TorusAbelianizationSanity

open Published3 (TorusKnotGroup)
open Published3.TorusKnotGroup (a b)

/-- The generator `a` goes to `t ^ q`. -/
theorem torusAbelianization_a (p q : ℤ) :
    torusAbelianization p q (a p q) = Multiplicative.ofAdd q :=
  TorusKnotGroup.lift_a _ _ _

/-- The generator `b` goes to `t ^ p`. -/
theorem torusAbelianization_b (p q : ℤ) :
    torusAbelianization p q (b p q) = Multiplicative.ofAdd p :=
  TorusKnotGroup.lift_b _ _ _

/-- The central element `a ^ p = b ^ q` goes to `t ^ (p * q)`. -/
theorem torusAbelianization_zpow (p q : ℤ) :
    torusAbelianization p q (a p q ^ p) = Multiplicative.ofAdd (p * q) := by
  rw [map_zpow, torusAbelianization_a, ← ofAdd_zsmul, smul_eq_mul]

/-- For the trefoil `T(2, 3)` the element `a * b⁻¹` goes to `t`. -/
theorem torusAbelianization_trefoil :
    torusAbelianization 2 3 (a 2 3 * (b 2 3)⁻¹) = Multiplicative.ofAdd 1 := by
  rw [map_mul, map_inv, torusAbelianization_a, torusAbelianization_b, ← ofAdd_neg, ← ofAdd_add]
  rfl

/-- The homomorphism is onto exactly when `p` and `q` are coprime. -/
theorem surjective_torusAbelianization_iff (p q : ℤ) :
    Function.Surjective (torusAbelianization p q) ↔ IsCoprime p q := by
  have h : (torusAbelianization p q).range =
      Subgroup.closure {Multiplicative.ofAdd q, Multiplicative.ofAdd p} := by
    rw [MonoidHom.range_eq_map, ← TorusKnotGroup.closure_pair, MonoidHom.map_closure,
      Set.image_pair, torusAbelianization_a, torusAbelianization_b]
  constructor
  · intro hs
    obtain ⟨v, u, huv⟩ := Subgroup.mem_closure_pair.1 (h.le (hs (Multiplicative.ofAdd 1)))
    refine ⟨u, v, ?_⟩
    rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add] at huv
    exact (add_comm _ _).trans (Multiplicative.ofAdd.injective huv)
  · rintro ⟨u, v, huv⟩ t
    refine ⟨(b p q ^ u * a p q ^ v) ^ t.toAdd, ?_⟩
    rw [map_zpow, map_mul, map_zpow, map_zpow, torusAbelianization_a, torusAbelianization_b,
      ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, smul_eq_mul, smul_eq_mul, huv, ← ofAdd_zsmul,
      smul_eq_mul, mul_one, ofAdd_toAdd]

/-- For coprime `p` and `q` the homomorphism is the abelianisation: every homomorphism from the
group to a commutative group factors through it in exactly one way. -/
theorem existsUnique_comp_torusAbelianization {p q : ℤ} (h : IsCoprime p q) {A : Type*}
    [CommGroup A] (f : TorusKnotGroup p q →* A) :
    ∃! g : Multiplicative ℤ →* A, g.comp (torusAbelianization p q) = f := by
  have hs := (surjective_torusAbelianization_iff p q).2 h
  obtain ⟨u, v, huv⟩ := h
  have hf := congrArg f (TorusKnotGroup.a_zpow p q)
  rw [map_zpow, map_zpow] at hf
  have h0 : (zpowersHom A (f (b p q) ^ u * f (a p q) ^ v)).comp (torusAbelianization p q) = f := by
    refine TorusKnotGroup.hom_ext ?_ ?_
    · rw [MonoidHom.comp_apply, torusAbelianization_a, zpowersHom_apply, toAdd_ofAdd, mul_zpow,
        ← zpow_mul, mul_comm u q, zpow_mul, ← hf, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p u,
        huv, zpow_one]
    · rw [MonoidHom.comp_apply, torusAbelianization_b, zpowersHom_apply, toAdd_ofAdd, mul_zpow,
        ← zpow_mul (f (a p q)), mul_comm v p, zpow_mul (f (a p q)), hf, ← zpow_mul, ← zpow_mul,
        ← zpow_add, mul_comm q v, huv, zpow_one]
  exact ⟨_, h0, fun g hg => (MonoidHom.cancel_right hs).1 (hg.trans h0.symm)⟩

/-- For coprime `p` and `q` the kernel of the homomorphism is the commutator subgroup. -/
theorem ker_torusAbelianization {p q : ℤ} (h : IsCoprime p q) :
    (torusAbelianization p q).ker = commutator (TorusKnotGroup p q) := by
  obtain ⟨g, hg, -⟩ := existsUnique_comp_torusAbelianization h
    (Abelianization.of (G := TorusKnotGroup p q))
  apply le_antisymm
  · intro x hx
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← hg, MonoidHom.comp_apply,
      MonoidHom.mem_ker.1 hx, map_one]
  · exact Abelianization.commutator_subset_ker _

/-- For the torus knot `T(2, 2n + 1)` the meridian goes to the generator `t`, and the longitude to
`1`: it bounds a surface in the complement of the knot. -/
theorem torusAbelianization_meridian (n : ℤ) (f : _root_.TorusKnotGroup n →* Multiplicative ℤ)
    (hf : f = torusAbelianization 2 (2 * n + 1)) :
    f (_root_.TorusKnotGroup.meridian n) = Multiplicative.ofAdd 1 ∧
      f (_root_.TorusKnotGroup.longitude n) = 1 := by
  have ha : f (.of 0) = Multiplicative.ofAdd (2 * n + 1) := hf ▸ torusAbelianization_a _ _
  have hb : f (.of 1) = Multiplicative.ofAdd 2 := hf ▸ torusAbelianization_b _ _
  have hm : f (_root_.TorusKnotGroup.meridian n) = Multiplicative.ofAdd 1 := by
    rw [_root_.TorusKnotGroup.meridian, map_mul, map_zpow, ha, hb, ← ofAdd_zsmul, ← ofAdd_add,
      smul_eq_mul]
    ring_nf
  refine ⟨hm, ?_⟩
  rw [_root_.TorusKnotGroup.longitude, map_mul, map_zpow, hm, map_pow, ha, ← ofAdd_zsmul,
    ← ofAdd_nsmul, ← ofAdd_add, smul_eq_mul, nsmul_eq_mul, ofAdd_eq_one]
  push_cast
  ring

/-- Non-example. For `p = q = 2`, which are not coprime, the homomorphism is not the abelianisation:
the element `a * b⁻¹` goes to `1`, but it is not a product of commutators. -/
theorem ker_torusAbelianization_two_two :
    (torusAbelianization 2 2).ker ≠ commutator (TorusKnotGroup 2 2) := by
  intro h
  have hx : a 2 2 * (b 2 2)⁻¹ ∈ (torusAbelianization 2 2).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, torusAbelianization_a, torusAbelianization_b,
      mul_inv_cancel]
  rw [h] at hx
  have h2 := MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker
    (TorusKnotGroup.lift (-1 : ℤˣ) 1 (by decide)) hx)
  rw [map_mul, map_inv, TorusKnotGroup.lift_a, TorusKnotGroup.lift_b] at h2
  exact absurd h2 (by decide)

end TorusAbelianizationSanity

end Published.KnotGroup
