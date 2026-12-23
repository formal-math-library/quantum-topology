import Canon.Published3.GroupTheory.CyclicProduct
import Mathlib.Tactic

/-!
# Tests of free products of cyclic groups

The orders of the generators, the universal property and the quotient map from the free group, and
the Hurwitz move: its values, for involutions too, and the braid relations.
-/

namespace Published3.CyclicProductSanity

open CyclicProduct

variable {ι : Type*} {k : ℕ}

/-! ### The free product -/

/-- The generators have order `k`. -/
theorem orderOf_gen (a : ι) : orderOf (gen a : CyclicProduct ι k) = k := by
  rw [gen, orderOf_injective _ (Monoid.CoprodI.of_injective a), orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_one]

/-- The `k`-th power of a generator is trivial. -/
theorem gen_pow (a : ι) : (gen a : CyclicProduct ι k) ^ k = 1 :=
  orderOf_dvd_iff_pow_eq_one.1 (orderOf_gen a).dvd

/-- Elements `g a` with `g a ^ k = 1` of a group define a homomorphism with `x_a ↦ g a`. -/
theorem exists_hom {G : Type*} [Group G] (g : ι → G) (hg : ∀ a, g a ^ k = 1) :
    ∃ f : CyclicProduct ι k →* G, ∀ a, f (gen a) = g a := by
  refine ⟨Monoid.CoprodI.lift fun a => AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift k ⟨zmultiplesHom (Additive G) (Additive.ofMul (g a)), ?_⟩), fun a => ?_⟩
  · rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hg, ofMul_one]
  · rw [gen, Monoid.CoprodI.lift_of, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
      Function.comp_apply, toAdd_ofAdd, ← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply,
      one_zsmul, toMul_ofMul]

/-- The free product is the quotient of the free group by the normal closure of the `k`-th powers of
the free generators. -/
theorem surjective_and_ker (ι : Type*) (k : ℕ) :
    Function.Surjective (FreeGroup.lift (gen : ι → CyclicProduct ι k)) ∧
      (FreeGroup.lift (gen : ι → CyclicProduct ι k)).ker =
        Subgroup.normalClosure (Set.range fun a : ι => FreeGroup.of a ^ k) := by
  set N := Subgroup.normalClosure (Set.range fun a : ι => FreeGroup.of a ^ k) with hN
  have hle : N ≤ (FreeGroup.lift (gen : ι → CyclicProduct ι k)).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow, FreeGroup.lift_apply_of, gen_pow]
  obtain ⟨f, hf⟩ := exists_hom (k := k) (fun a : ι => (QuotientGroup.mk' N (FreeGroup.of a)))
    fun a => by
      rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.subset_normalClosure ⟨a, rfl⟩
  have h1 : f.comp (FreeGroup.lift gen) = QuotientGroup.mk' N := FreeGroup.ext_hom _ _ fun a => by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, hf]
  have h2 : (QuotientGroup.lift N (FreeGroup.lift gen) hle).comp f = MonoidHom.id _ :=
    hom_ext fun a => by
      rw [MonoidHom.comp_apply, hf, MonoidHom.id_apply]
      exact FreeGroup.lift_apply_of
  constructor
  · intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective N (f x)
    refine ⟨y, ?_⟩
    have h3 := DFunLike.congr_fun h2 x
    rw [MonoidHom.comp_apply, ← hy] at h3
    exact h3
  · refine le_antisymm (fun x hx => ?_) hle
    rw [← QuotientGroup.ker_mk' N, ← h1, MonoidHom.mem_ker, MonoidHom.comp_apply,
      MonoidHom.mem_ker.1 hx, map_one]

/-- For `k = 1` the free product is trivial. -/
theorem subsingleton_one (ι : Type*) : Subsingleton (CyclicProduct ι 1) := by
  have h : MonoidHom.id (CyclicProduct ι 1) = 1 := hom_ext fun a => by
    rw [MonoidHom.id_apply, MonoidHom.one_apply, ← pow_one (gen a), gen_pow]
  exact ⟨fun x y => (DFunLike.congr_fun h x).trans (DFunLike.congr_fun h y).symm⟩

/-- Two involutions generate a group that is not commutative. -/
theorem gen_mul_gen_ne : (gen 0 * gen 1 : CyclicProduct (Fin 2) 2) ≠ gen 1 * gen 0 := by
  intro h
  obtain ⟨f, hf⟩ := exists_hom (k := 2)
    (![Equiv.swap 0 1, Equiv.swap 1 2] : Fin 2 → Equiv.Perm (Fin 3)) (by decide)
  have h' := congrArg f h
  rw [map_mul, map_mul, hf, hf] at h'
  revert h'
  decide

/-! ### The Hurwitz move -/

variable [DecidableEq ι]

/-- The move keeps the product `x_a x_b`. -/
theorem twist_mul (a b : ι) : twist a b (gen a * gen b : CyclicProduct ι k) = gen a * gen b := by
  change twistHom a b (gen a * gen b) = _
  rw [map_mul, twistHom_gen_left, twistHom_gen_right, inv_mul_cancel_right]

/-- The values of the move on the generators. -/
theorem twist_gen (a b : ι) :
    twist a b (gen a : CyclicProduct ι k) = gen a * gen b * (gen a)⁻¹ ∧
      twist a b (gen b : CyclicProduct ι k) = gen a ∧
      ∀ c, c ≠ a → c ≠ b → twist a b (gen c : CyclicProduct ι k) = gen c :=
  ⟨twistHom_gen_left a b, twistHom_gen_right a b, fun _ => twistHom_gen_of_ne⟩

omit [DecidableEq ι] in
/-- Two automorphisms that agree on the generators are equal. -/
theorem mulAut_ext {f g : MulAut (CyclicProduct ι k)} (h : ∀ a, f (gen a) = g (gen a)) : f = g :=
  MulEquiv.toMonoidHom_injective (hom_ext h)

/-- The moves of two disjoint pairs of factors commute. -/
theorem commute_twist {a b c d : ι} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Commute (twist a b : MulAut (CyclicProduct ι k)) (twist c d) := by
  have h1 := twist_gen (k := k) a b
  have h2 := twist_gen (k := k) c d
  refine mulAut_ext fun e => ?_
  rw [MulAut.mul_apply, MulAut.mul_apply]
  by_cases ha : e = a
  · subst ha
    rw [h2.2.2 _ hac had, h1.1, map_mul, map_mul, map_inv, h2.2.2 _ hac had, h2.2.2 _ hbc hbd]
  by_cases hb : e = b
  · subst hb
    rw [h2.2.2 _ hbc hbd, h1.2.1, h2.2.2 _ hac had]
  rw [h1.2.2 _ ha hb]
  by_cases hc : e = c
  · subst hc
    rw [h2.1, map_mul, map_mul, map_inv, h1.2.2 _ ha hb, h1.2.2 _ had.symm hbd.symm]
  by_cases hd : e = d
  · subst hd
    rw [h2.2.1, h1.2.2 _ hac.symm hbc.symm]
  rw [h2.2.2 _ hc hd, h1.2.2 _ ha hb]

/-- The moves of the factors `a, b` and `b, c` satisfy the braid relation. -/
theorem twist_braid {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (twist a b * twist b c * twist a b : MulAut (CyclicProduct ι k)) =
      twist b c * twist a b * twist b c := by
  have h1 := twist_gen (k := k) a b
  have h2 := twist_gen (k := k) b c
  have h1c := h1.2.2 c hac.symm hbc.symm
  have h2a := h2.2.2 a hab hac
  refine mulAut_ext fun e => ?_
  simp only [MulAut.mul_apply]
  by_cases ha : e = a
  · subst ha
    simp only [h1.1, h1.2.1, h2.1, h1c, h2a, map_mul, map_inv]
    group
  by_cases hb : e = b
  · subst hb
    simp only [h1.1, h1.2.1, h2.1, h2.2.1, h1c, h2a, map_mul, map_inv]
  by_cases hc : e = c
  · subst hc
    simp only [h1.2.1, h2.2.1, h1c, h2a]
  rw [h1.2.2 _ ha hb, h2.2.2 _ hb hc, h1.2.2 _ ha hb, h2.2.2 _ hb hc]

/-- For involutions, `k = 2`, the move sends `x_a` to `x_a x_b x_a` and `x_b` to `x_a`, and the move
of `b` and `a` is its inverse. -/
theorem twist_two (a b : ι) :
    twist a b (gen a : CyclicProduct ι 2) = gen a * gen b * gen a ∧
      twist a b (gen b : CyclicProduct ι 2) = gen a ∧
      (twist a b : MulAut (CyclicProduct ι 2))⁻¹ = twist b a := by
  have h (c : ι) : (gen c : CyclicProduct ι 2) * gen c = 1 := by rw [← sq, gen_pow]
  have hinv (c : ι) : (gen c : CyclicProduct ι 2)⁻¹ = gen c := inv_eq_of_mul_eq_one_left (h c)
  refine ⟨(twistHom_gen_left a b).trans (by rw [hinv]), twistHom_gen_right a b, ?_⟩
  refine MulEquiv.toMonoidHom_injective (hom_ext fun c => ?_)
  change untwistHom a b (gen c) = twistHom b a (gen c)
  by_cases ha : c = a
  · rw [ha, untwistHom_gen_left, twistHom_gen_right]
  by_cases hb : c = b
  · rw [hb, untwistHom_gen_right, twistHom_gen_left, hinv]
  · rw [untwistHom_gen_of_ne ha hb, twistHom_gen_of_ne hb ha]

/-- The full twist of two factors, the square of the move, conjugates both generators by
`x_a x_b`. -/
theorem twist_twist (a b : ι) :
    twist a b (twist a b (gen a : CyclicProduct ι k)) =
        gen a * gen b * gen a * (gen a * gen b)⁻¹ ∧
      twist a b (twist a b (gen b : CyclicProduct ι k)) =
        gen a * gen b * gen b * (gen a * gen b)⁻¹ := by
  have h (x : CyclicProduct ι k) : twist a b x = twistHom a b x := rfl
  simp only [h, twistHom_gen_left, twistHom_gen_right, map_mul, map_inv]
  constructor <;> group

end Published3.CyclicProductSanity
