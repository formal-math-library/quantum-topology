/-
Tests for `Canon.Published2.SurfaceGroup.CyclicCover`: the homomorphism of a cyclic covering.
-/
import Canon.Lemmas.Links2.SurfaceGroup.CyclicCover
import Canon.Published2.SurfaceGroup.CyclicCover

/-!
# Tests for the homomorphism of a cyclic covering

* It belongs to a covering of degree `m`: it is injective, and its image has index `m`.
* The covering is cyclic: the image is the kernel of a homomorphism onto `ℤ/m`, the sum of the
  exponents of the generator `a 0`. So it is normal, and the generator `a 0` permutes the sheets
  cyclically.
* Values: in degree one it is an isomorphism; for the torus it is the inclusion of a sublattice; in
  genus two the handles of the covering surface lie over the second handle and over the first one.
-/

namespace Published2.SurfaceGroup.CyclicCoverSanity

variable {m g : ℕ}

/-- A covering induces an injective homomorphism. -/
theorem injective_cyclicCover (hm : 0 < m) : Function.Injective (cyclicCover m g) :=
  cyclicCover_injective hm

/-- The covering has `m` sheets. -/
theorem index_cyclicCover (hm : 0 < m) : (cyclicCover m g).range.index = m :=
  index_range_cyclicCover hm

/-- The loops that lift to loops are those whose class in homology modulo `m` has the coordinate
zero at `a 0`. -/
theorem mem_range_cyclicCover_iff (hm : 0 < m) (x : SurfaceGroup (g + 1)) :
    x ∈ (cyclicCover m g).range ↔ (homologyClass (ZMod m) (g + 1) x).toAdd (.inl 0) = 0 :=
  mem_range_cyclicCover hm

/-- The covering is regular. -/
theorem normal_range_cyclicCover (hm : 0 < m) : (cyclicCover m g).range.Normal := by
  rw [range_cyclicCover hm]
  infer_instance

/-- A power of `a 0` is a loop of the covering surface exactly when `m` divides the exponent. -/
theorem pow_mem_range_cyclicCover_iff (hm : 0 < m) (k : ℕ) :
    (PresentedGroup.of (.inl 0) : SurfaceGroup (g + 1)) ^ k ∈ (cyclicCover m g).range ↔ m ∣ k := by
  rw [range_cyclicCover hm, MonoidHom.mem_ker, map_pow, exponentSum_gen, if_pos rfl, ← ofAdd_nsmul,
    nsmul_one, ofAdd_eq_one, ZMod.natCast_eq_zero_iff]

/-- The covering of degree one is an isomorphism. -/
theorem bijective_cyclicCover_one : Function.Bijective (cyclicCover 1 g) :=
  ⟨cyclicCover_injective one_pos, MonoidHom.range_eq_top.1
    (Subgroup.index_eq_one.1 (index_range_cyclicCover one_pos))⟩

/-- The torus: the generators `a` and `b` go to `a ^ m` and `b`. -/
theorem cyclicCover_zero :
    cyclicCover m 0 (PresentedGroup.of (.inl 0)) = PresentedGroup.of (.inl 0) ^ m ∧
      cyclicCover m 0 (PresentedGroup.of (.inr 0)) = PresentedGroup.of (.inr 0) :=
  ⟨cyclicCover_inl_zero, cyclicCover_inr_zero⟩

/-- Genus three over genus two: the handles of the covering surface go to `a ^ 2, b`, to `c, d` and
to `a c a⁻¹, a d a⁻¹`, for the generators `a, b, c, d` in genus two. -/
theorem cyclicCover_two_one (a b c d : SurfaceGroup 2) (ha : a = PresentedGroup.of (.inl 0))
    (hb : b = PresentedGroup.of (.inr 0)) (hc : c = PresentedGroup.of (.inl 1))
    (hd : d = PresentedGroup.of (.inr 1)) :
    (∀ i : Fin 3, cyclicCover 2 1 (PresentedGroup.of (.inl i)) = ![a ^ 2, c, a * c * a⁻¹] i) ∧
      ∀ i : Fin 3, cyclicCover 2 1 (PresentedGroup.of (.inr i)) = ![b, d, a * d * a⁻¹] i := by
  subst ha hb hc hd
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  · exact cyclicCover_inl_zero
  · exact (cyclicCover_inl_succ (m := 2) (g := 1) 0).trans (by simp; rfl)
  · exact (cyclicCover_inl_succ (m := 2) (g := 1) 1).trans (by simp; rfl)
  · exact cyclicCover_inr_zero
  · exact (cyclicCover_inr_succ (m := 2) (g := 1) 0).trans (by simp; rfl)
  · exact (cyclicCover_inr_succ (m := 2) (g := 1) 1).trans (by simp; rfl)

end Published2.SurfaceGroup.CyclicCoverSanity
