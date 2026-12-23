/-
Values and tests of the mirror automorphism of the braid group.
-/
import Canon.Braid.Representative
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.Generators
import Canon.Lemmas.Braid.GeometricSymmetry
import Canon.Published3.Braid.Mirror

/-!
# Values and tests of the mirror image of a braid

The automorphism inverts every letter of a word, is an involution, and is the only homomorphism with
its values on the generators.  It keeps the permutation of a braid and changes the sign of its
exponent sum, so that it is not an inner automorphism.  Reflecting a geometric braid in the plane of
its picture gives a geometric braid of the mirror image.
-/

namespace Published3.Braid.MirrorSanity

open _root_.Braid _root_.Braid.BraidGroup

/-- The mirror image of a generator is its inverse. -/
theorem mirror_generator (n : ℕ) (i : Fin (n - 1)) : mirror n (σ i) = (σ i)⁻¹ :=
  mirror_σ i

/-- The mirror image of the mirror image of a braid is the braid. -/
theorem mirror_mirror_self (n : ℕ) (b : BraidGroup n) : mirror n (mirror n b) = b :=
  (mirror n).symm_apply_apply b

/-- Every crossing of a word is exchanged with its inverse, and the order of the letters stays. -/
theorem mirror_word (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    mirror n (mk n (FreeGroup.mk w)) = mk n (FreeGroup.mk (w.map fun a => (a.1, !a.2))) := by
  rw [mk_eq_lift, FreeGroup.lift_mk, FreeGroup.lift_mk, map_list_prod, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  cases h : a.2 <;> simp [h]

/-- A homomorphism that inverts the generators is the mirror image. -/
theorem eq_mirror (n : ℕ) (f : BraidGroup n →* BraidGroup n) (h : ∀ i, f (σ i) = (σ i)⁻¹) :
    f = (mirror n).toMonoidHom :=
  hom_ext fun i => by
    rw [h]
    exact (mirror_generator n i).symm

/-- The strands of the mirror image are permuted in the same way. -/
theorem toPerm_mirror_eq (n : ℕ) (b : BraidGroup n) : toPerm n (mirror n b) = toPerm n b := by
  have h : (toPerm n).comp (mirror n).toMonoidHom = toPerm n :=
    hom_ext fun i => by
      change toPerm n (mirror n (σ i)) = toPerm n (σ i)
      rw [mirror_generator, map_inv, toPerm_σ]
      exact Equiv.swap_inv _ _
  exact DFunLike.congr_fun h b

/-- The exponent sum changes its sign. -/
theorem exponentSum_mirror (n : ℕ) (b : BraidGroup n) :
    exponentSum n (mirror n b) = (exponentSum n b)⁻¹ := by
  have h : (exponentSum n).comp (mirror n).toMonoidHom = (exponentSum n)⁻¹ :=
    hom_ext fun i => by
      show exponentSum n (mirror n (σ i)) = (exponentSum n (σ i))⁻¹
      rw [mirror_generator, map_inv]
  exact DFunLike.congr_fun h b

/-- On two or more strands the mirror image is not given by conjugation with a braid. -/
theorem mirror_ne_conj (n : ℕ) (hn : 2 ≤ n) (g : BraidGroup n) : mirror n ≠ MulAut.conj g := by
  intro h
  have h1 := exponentSum_mirror n (σ ⟨0, by omega⟩)
  rw [h, MulAut.conj_apply, exponentSum_conj, exponentSum_σ] at h1
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

/-- Two strands: the mirror image of a braid is its inverse. -/
theorem mirror_two (b : BraidGroup 2) : mirror 2 b = b⁻¹ := by
  apply twoEquivInt.injective
  rw [twoEquivInt_apply, twoEquivInt_apply, exponentSum_mirror, map_inv]

/-- Three strands: the mirror image of a braid is in general not its inverse, since the order of the
factors is kept. -/
theorem mirror_three : mirror 3 (σ 0 * σ 1) ≠ (σ 0 * σ 1)⁻¹ := by
  intro h
  have h1 := congrArg (toPerm 3) h
  rw [toPerm_mirror_eq, map_inv, map_mul, toPerm_σ, toPerm_σ] at h1
  revert h1
  decide

/-- Conjugated with the half twist, the mirror image is the other reflection of braids, which sends
`σ_k` to the inverse of `σ_{n-k}`. -/
theorem garside_conj_mirror (n : ℕ) (i : Fin (n - 1)) :
    garside n * mirror n (σ i) * (garside n)⁻¹ = (σ i.rev)⁻¹ := by
  rw [mirror_generator, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← mul_assoc,
    ← garside_mul_σ, mul_inv_cancel_right]

private theorem reflect_eq_iff (p : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ) :
    !₂[p 0, -p 1, p 2] = !₂[a, b, c] ↔ p = !₂[a, -b, c] := by
  simp [← WithLp.ofLp_injective 2 |>.eq_iff, funext_iff, Fin.forall_fin_succ, neg_eq_iff_eq_neg]

/-- Reflected in the plane of its picture, a geometric braid of class `b` becomes a geometric braid
of the class `mirror n b`. -/
theorem isGeometricBraidOf_mirror (n : ℕ) (b : BraidGroup n) (β : Set (EuclideanSpace ℝ (Fin 3)))
    (h : IsGeometricBraidOf b β) :
    IsGeometricBraidOf (mirror n b) {p | !₂[p 0, -p 1, p 2] ∈ β} := by
  obtain ⟨w, Γ, rfl, hΓ, hend, hinj, hbox, h0, rfl⟩ := h
  refine ⟨w.map fun a => (a.1, !a.2), fun v k s => starRingEnd ℂ (Γ v k s), (mirror_word n w).symm,
    fun k => Complex.conjCLE.contDiff.comp (hΓ k), fun v hv k => by simp [hend v hv k],
    fun v hv s hs => (starRingEnd ℂ).injective.comp (hinj v hv s hs),
    fun v hv s hs k => by simpa using hbox v hv s hs k, ?_, ?_⟩
  · ext p
    rw [mem_geometricBraid_map_not, h0]
    simp only [Set.mem_ofPred_eq, reflect_eq_iff, Complex.conj_re, Complex.conj_im]
  · ext p
    simp only [Set.mem_ofPred_eq, reflect_eq_iff, Complex.conj_re, Complex.conj_im]

end Published3.Braid.MirrorSanity
