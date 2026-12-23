import Canon.Lemmas.Hopf.Taft
import Canon.Lemmas.Hopf.TwistedExponent
import Canon.Lemmas.Hopf.TwistedExponentBaseChange
import Canon.Lemmas.Hopf.TwistedExponentDual
import Canon.RingTheory.HopfAlgebra.TwistedExponent
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the exponent of Etingof and Gelaki

* The powers of index `0`, `1` and `2`, and the recursion.
* A group-like element has its powers; a skew-primitive element `x`, with `S² x = q x` and
  `r q = 1`, goes to `∑ rⁱ gⁱ x`.
* Etingof and Gelaki's observation that an exponent dividing `2` forces `S³ = id`, so that the Hopf
  algebra is commutative and cocommutative.
* The other properties in their list: the trivial powers are those whose index the exponent divides,
  it is a multiple of the order of each group-like element, and it is computed for tensor products,
  duals and extensions of the field and divided by those of Hopf subalgebras and quotients.
* The exponent of a group algebra is that of the group; the trivial and cyclic groups give `1`
  and `4`.
* In the Taft algebra of dimension nine over a ring of characteristic `c` the exponent is `3 c`, so
  infinite in characteristic `0`; the powers of `x` tell `S⁻²` from `S²` and from the identity.
-/

namespace Hopf.TwistedExponentSanity

open Coalgebra TensorProduct WithConv HopfAlgebra

section General

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  (hS : Function.Bijective (antipode R : A → A))

/-- The power `0` is the unit of convolution. -/
theorem twisted_zero (h : A) :
    twistedSweedlerPower R A hS 0 h = counit (R := R) h • (1 : A) := by
  simp [twistedSweedlerPower, Algebra.algebraMap_eq_smul_one]

/-- The recursion: the new last factor is twisted by `S⁻²ⁿ`. -/
theorem twisted_succ (n : ℕ) (h : A) :
    twistedSweedlerPower R A hS (n + 1) h =
      LinearMap.mul' R A (TensorProduct.map (twistedSweedlerPower R A hS n)
        (((LinearEquiv.ofBijective _ hS).symm.toLinearMap : Module.End R A) ^ (2 * n))
          (comul h)) :=
  rfl

/-- The first power is the identity. -/
theorem twisted_one (h : A) : twistedSweedlerPower R A hS 1 h = h := by
  simp [twistedSweedlerPower, Module.End.one_eq_id]

/-- The inverse of the antipode is inverse to it. -/
theorem symm_antipode (a : A) : (LinearEquiv.ofBijective _ hS).symm (antipode R a) = a :=
  (LinearEquiv.ofBijective _ hS).symm_apply_apply a

/-- An element scaled by `q` under `S²` is scaled by `rⁱ` under `S⁻²ⁱ` when `r q = 1`. -/
theorem symm_pow_eq_smul {x : A} {q r : R} (hx : antipode R (antipode R x) = q • x)
    (hr : r * q = 1) (i : ℕ) :
    (((LinearEquiv.ofBijective _ hS).symm.toLinearMap : Module.End R A) ^ (2 * i)) x =
      r ^ i • x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (LinearEquiv.ofBijective _ hS).symm x = r • antipode R x := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, map_smul, hx, smul_smul,
        hr, one_smul]
    rw [mul_add_one, pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
    simp only [LinearEquiv.coe_coe, map_smul, h1, smul_smul, symm_antipode, pow_succ]

/-- The even negative powers of the antipode fix group-like elements. -/
theorem symm_pow_groupLike {g : A} (hg : IsGroupLikeElem R g) (i : ℕ) :
    (((LinearEquiv.ofBijective _ hS).symm.toLinearMap : Module.End R A) ^ (2 * i)) g = g := by
  simpa using symm_pow_eq_smul hS (q := 1) (r := 1)
    (by rw [hg.antipode_antipode, one_smul]) (one_mul 1) i

/-- The twisted powers of a group-like element are its powers. -/
theorem twisted_groupLike {g : A} (hg : IsGroupLikeElem R g) (n : ℕ) :
    twistedSweedlerPower R A hS n g = g ^ n := by
  induction n with
  | zero => rw [twisted_zero, hg.counit_eq_one, one_smul, pow_zero]
  | succ n ih =>
    rw [twisted_succ, hg.comul_eq_tmul_self, TensorProduct.map_tmul, LinearMap.mul'_apply, ih,
      symm_pow_groupLike hS hg, pow_succ]

/-- For a skew-primitive `x` with `S² x = q x` and `r q = 1`, the `n`-th twisted power is
`∑ rⁱ gⁱ x`, as in the example of Etingof and Gelaki. -/
theorem twisted_skewPrimitive {g x : A} (hg : IsGroupLikeElem R g)
    (hc : comul (R := R) x = x ⊗ₜ 1 + g ⊗ₜ x) (he : counit (R := R) x = 0) {q r : R}
    (hx : antipode R (antipode R x) = q • x) (hr : r * q = 1) (n : ℕ) :
    twistedSweedlerPower R A hS n x = ∑ i ∈ Finset.range n, r ^ i • (g ^ i * x) := by
  induction n with
  | zero => rw [twisted_zero, he, zero_smul, Finset.sum_range_zero]
  | succ n ih =>
    rw [twisted_succ, hc, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.mul'_apply, ih, symm_pow_groupLike hS .one, mul_one,
      twisted_groupLike hS hg, symm_pow_eq_smul hS hx hr, mul_smul_comm, Finset.sum_range_succ]

/-- The second power is `h ↦ ∑ h₁ S⁻²(h₂)`. -/
theorem twisted_two (h : A) :
    twistedSweedlerPower R A hS 2 h =
      LinearMap.mul' R A (TensorProduct.map LinearMap.id
        ((LinearEquiv.ofBijective _ hS).symm.toLinearMap ∘ₗ
          (LinearEquiv.ofBijective _ hS).symm.toLinearMap) (comul h)) := by
  have h1 : twistedSweedlerPower R A hS 1 = LinearMap.id := LinearMap.ext (twisted_one hS)
  rw [twisted_succ, h1, mul_one, pow_two]
  rfl

/-- If the second twisted power is trivial, the third power of the antipode is the identity. -/
theorem antipode_pow_three_of_two
    (h : ∀ a : A, twistedSweedlerPower R A hS 2 a = counit (R := R) a • (1 : A)) (a : A) :
    antipode R (antipode R (antipode R a)) = a := by
  set T : A →ₗ[R] A := (LinearEquiv.ofBijective _ hS).symm.toLinearMap ∘ₗ
    (LinearEquiv.ofBijective _ hS).symm.toLinearMap
  have hr : toConv (LinearMap.id (R := R) (M := A)) * toConv T = 1 := by
    refine WithConv.ext (LinearMap.ext fun b => ?_)
    exact ((twisted_two hS b).symm.trans (h b)).trans (Algebra.algebraMap_eq_smul_one _).symm
  have hl : toConv (antipode R : A →ₗ[R] A) * toConv LinearMap.id = 1 := by
    refine WithConv.ext (LinearMap.ext fun b => ?_)
    exact mul_antipode_rTensor_comul_apply b
  have he : antipode R a = (LinearEquiv.ofBijective _ hS).symm
      ((LinearEquiv.ofBijective _ hS).symm a) :=
    LinearMap.congr_fun (congrArg WithConv.ofConv (left_inv_eq_right_inv hl hr)) a
  have ha : ∀ b, antipode R ((LinearEquiv.ofBijective _ hS).symm b) = b :=
    (LinearEquiv.ofBijective _ hS).apply_symm_apply
  rw [he, ha, ha]

/-- The exponent is bounded by every positive `n` with trivial twisted power. -/
theorem twistedExponent_le {n : ℕ} (hn : 0 < n)
    (h : ∀ x : A, twistedSweedlerPower R A hS n x = counit (R := R) x • (1 : A)) :
    twistedExponent R A hS ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

/-- If some positive twisted power is trivial, the exponent is positive and its power is
trivial. -/
theorem twistedExponent_spec {n : ℕ} (hn : 0 < n)
    (h : ∀ x : A, twistedSweedlerPower R A hS n x = counit (R := R) x • (1 : A)) :
    0 < twistedExponent R A hS ∧ ∀ x : A,
      twistedSweedlerPower R A hS (twistedExponent R A hS) x = counit (R := R) x • (1 : A) :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧
    ∀ h : A, twistedSweedlerPower R A hS n h = counit (R := R) h • (1 : A)}) ⟨n, hn, h⟩

/-- The exponent `0` says that no positive twisted power is trivial. -/
theorem twistedExponent_eq_zero_iff :
    twistedExponent R A hS = 0 ↔
      ∀ n, 0 < n → ¬ ∀ x : A, twistedSweedlerPower R A hS n x = counit (R := R) x • (1 : A) := by
  constructor
  · intro h0 n hn h
    exact (twistedExponent_spec hS hn h).1.ne' h0
  · intro h
    exact Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem fun n hn => h n hn.1 hn.2))

end General

section Properties

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B]
  [HopfAlgebra R B] (hA : Function.Bijective (antipode R : A → A))
  (hB : Function.Bijective (antipode R : B → B))

/-- **Divisibility.** A twisted power is trivial exactly if the exponent divides its index; so the
order of a group-like element divides the exponent. -/
theorem twistedExponent_dvd :
    (∀ n, twistedExponent R A hA ∣ n ↔
      ∀ a : A, twistedSweedlerPower R A hA n a = counit (R := R) a • (1 : A)) ∧
    ∀ g : A, IsGroupLikeElem R g → orderOf g ∣ twistedExponent R A hA :=
  ⟨fun _ => twistedExponent_dvd_iff hA, fun _ => orderOf_dvd_twistedExponent hA⟩

/-- **Tensor products.** The exponent of a tensor product is the least common multiple. -/
theorem twistedExponent_tensorProduct
    (hAB : Function.Bijective (antipode R : A ⊗[R] B → A ⊗[R] B)) :
    twistedExponent R (A ⊗[R] B) hAB =
      (twistedExponent R A hA).lcm (twistedExponent R B hB) :=
  twistedExponent_tensor hA hB hAB

/-- **Hopf subalgebras and quotients.** Their exponents divide the exponent. -/
theorem twistedExponent_dvd_of_hom (f : A →ₐc[R] B) :
    (Function.Injective f → twistedExponent R A hA ∣ twistedExponent R B hB) ∧
      (Function.Surjective f → twistedExponent R B hB ∣ twistedExponent R A hA) :=
  ⟨twistedExponent_dvd_of_injective hA hB f, twistedExponent_dvd_of_surjective hA hB f⟩

/-- **Exponent two.** A Hopf algebra of exponent two is commutative and cocommutative. -/
theorem comm_of_twistedExponent_eq_two (h : twistedExponent R A hA = 2) :
    (∀ a b : A, a * b = b * a) ∧ IsCocomm R A :=
  ⟨mul_comm_of_twistedExponent_dvd_two hA h.dvd, isCocomm_of_twistedExponent_dvd_two hA h.dvd⟩

/-- **Duals.** The dual of a finite free Hopf algebra has the same exponent. -/
theorem twistedExponent_dual [Module.Free R A] [Module.Finite R A]
    (hD : Function.Bijective (antipode R : Dual R A → Dual R A)) :
    twistedExponent R (Dual R A) hD = twistedExponent R A hA :=
  Dual.twistedExponent_eq hA hD

/-- **Extensions of the field** keep the exponent. -/
theorem twistedExponent_extension {k H K : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Field K]
    [Algebra k K] (hH : Function.Bijective (antipode k : H → H))
    (hK : Function.Bijective (antipode K : K ⊗[k] H → K ⊗[k] H)) :
    twistedExponent K (K ⊗[k] H) hK = twistedExponent k H hH :=
  twistedExponent_baseChange hH hK

end Properties

section Group

open MonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The antipode of a group algebra is bijective. -/
theorem antipode_bijective_group :
    Function.Bijective (antipode R : MonoidAlgebra R G → MonoidAlgebra R G) := by
  refine Function.Involutive.bijective fun a => ?_
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g c => simp

/-- Values. The exponent of a group algebra is the exponent of the group. -/
theorem twistedExponent_group [Nontrivial R]
    (hS : Function.Bijective (antipode R : MonoidAlgebra R G → MonoidAlgebra R G)) :
    twistedExponent R (MonoidAlgebra R G) hS = Monoid.exponent G := by
  have hsingle : ∀ (n : ℕ) (g : G) (c : R),
      twistedSweedlerPower R (MonoidAlgebra R G) hS n (single g c) = single (g ^ n) c := by
    intro n g c
    have hg : IsGroupLikeElem R (single g (1 : R) : MonoidAlgebra R G) :=
      ⟨by simp, by simp⟩
    rw [show single g c = c • single g (1 : R) by simp, map_smul, twisted_groupLike hS hg,
      single_pow]
    simp
  have hiff : ∀ n, (∀ h : MonoidAlgebra R G, twistedSweedlerPower R (MonoidAlgebra R G) hS n h =
      counit (R := R) h • (1 : MonoidAlgebra R G)) ↔ ∀ g : G, g ^ n = 1 := by
    refine fun n => ⟨fun h g => ?_, fun h x => ?_⟩
    · have := h (single g 1)
      rw [hsingle] at this
      simp [MonoidAlgebra.one_def] at this
      exact (MonoidAlgebra.single_left_inj one_ne_zero).mp this
    · induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb, add_smul]
      | single g c => simp [hsingle, h g, MonoidAlgebra.one_def]
  rcases Nat.eq_zero_or_pos (Monoid.exponent G) with h0 | hpos
  · rw [h0, twistedExponent_eq_zero_iff]
    intro n hn h
    exact (Monoid.exponent_eq_zero_iff.mp h0) ⟨n, hn, (hiff n).mp h⟩
  · have hs := (hiff (Monoid.exponent G)).mpr Monoid.pow_exponent_eq_one
    refine le_antisymm (twistedExponent_le hS hpos hs) ?_
    obtain ⟨h1, h2⟩ := twistedExponent_spec hS hpos hs
    exact Monoid.exponent_min' _ h1 ((hiff _).mp h2)

end Group

/-- Value: the group algebra of the trivial group has exponent `1`. -/
theorem twistedExponent_trivialGroup
    (hS : Function.Bijective (antipode ℚ : MonoidAlgebra ℚ Unit → MonoidAlgebra ℚ Unit)) :
    twistedExponent ℚ (MonoidAlgebra ℚ Unit) hS = 1 := by
  rw [twistedExponent_group, Monoid.exp_eq_one_iff]
  infer_instance

/-- Value: the group algebra of the cyclic group of order four has exponent `4`. -/
theorem twistedExponent_cyclic_four
    (hS : Function.Bijective (antipode ℚ : MonoidAlgebra ℚ (Multiplicative (ZMod 4)) → _)) :
    twistedExponent ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 4))) hS = 4 := by
  rw [twistedExponent_group, IsCyclic.exponent_eq_card, Nat.card_congr Multiplicative.toAdd]
  simp

/-- Value: the group algebra of the integers has exponent `0`, that is, infinity. -/
theorem twistedExponent_laurent :
    twistedExponent ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) antipode_bijective_group = 0 := by
  rw [twistedExponent_group, Monoid.exponent_eq_zero_iff]
  rintro ⟨n, hn, h⟩
  have := h (Multiplicative.ofAdd 1)
  simp [← ofAdd_nsmul] at this
  omega

section Taft

variable {R : Type*} [CommRing R] (ζ : {ζ : R // ζ ^ 2 + ζ + 1 = 0})

/-- The antipode of the Taft algebra is bijective: its square is an automorphism. -/
theorem antipode_bijective_taft : Function.Bijective (antipode R : Taft ζ → Taft ζ) := by
  have h : ∀ a, antipode R (antipode R (antipode R (antipode R (antipode R (antipode R a))))) =
      (a : Taft ζ) := by
    intro a
    have hid : ∀ (c d : R) (hc : c ^ 3 = 1), c = 1 → d = 1 →
        Taft.scaleHom ζ c d hc = AlgHom.id R (Taft ζ) := by
      intro c d hc h1 h2
      subst h1 h2
      apply Taft.algHom_ext <;> simp
    rw [Taft.antipode_antipode_eq, Taft.antipode_antipode_eq, Taft.antipode_antipode_eq,
      Taft.scaleHom_scaleHom, Taft.scaleHom_scaleHom, hid _ _ _ (by simp)
        (by rw [mul_assoc, Taft.root_mul_root_mul_root]), AlgHom.id_apply]
  exact ⟨fun a b e => by rw [← h a, ← h b, e], fun b => ⟨_, h b⟩⟩

/-- Value. In the Taft algebra the second twisted power of `x` is `x + ζ² g x`: the second
factor carries `S⁻²`, not `S²`. -/
theorem twisted_two_taft (hS : Function.Bijective (antipode R : Taft ζ → Taft ζ)) :
    twistedSweedlerPower R (Taft ζ) hS 2 (Taft.x ζ) =
      Taft.x ζ + (ζ : R) ^ 2 • (Taft.g ζ * Taft.x ζ) := by
  have hg : IsGroupLikeElem R (Taft.g ζ) := ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩
  rw [twisted_skewPrimitive _ hg (Taft.comul_x ζ) (Taft.counit_x ζ)
    (q := (ζ : R)) (r := (ζ : R) ^ 2)
    (by rw [Taft.antipode_antipode_eq, Taft.scaleHom_x])
    (by rw [pow_two, mul_assoc, Taft.root_mul_root_mul_root])]
  simp [Finset.sum_range_succ]

/-- Value. In characteristic zero the exponent of the Taft algebra is `0`, that is, infinity:
the Hopf algebra is pointed and is no group algebra. -/
theorem twistedExponent_taft {K : Type*} [Field K] [CharZero K]
    (ζ : {ζ : K // ζ ^ 2 + ζ + 1 = 0}) :
    twistedExponent K (Taft ζ) (antipode_bijective_taft ζ) = 0 := by
  rw [twistedExponent_eq_zero_iff]
  intro n hn h
  have hg : IsGroupLikeElem K (Taft.g ζ) := ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩
  have hx := h (Taft.x ζ)
  rw [twisted_skewPrimitive _ hg (Taft.comul_x ζ) (Taft.counit_x ζ)
    (q := (ζ : K)) (r := (ζ : K) ^ 2)
    (by rw [Taft.antipode_antipode_eq, Taft.scaleHom_x])
    (by rw [pow_two, mul_assoc, Taft.root_mul_root_mul_root]),
    Taft.counit_x, zero_smul] at hx
  let e : Taft ζ →ₗ[K] K :=
    { toFun := fun p => p.c1.c0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he : ∀ i : ℕ, e (((ζ : K) ^ 2) ^ i • (Taft.g ζ ^ i * Taft.x ζ)) =
      if i % 3 = 0 then 1 else 0 := by
    intro i
    have h3 : i % 3 < 3 := Nat.mod_lt i (by norm_num)
    rw [pow_eq_pow_mod i (Taft.g_pow_three ζ),
      pow_eq_pow_mod i (show ((ζ : K) ^ 2) ^ 3 = 1 by
        rw [← pow_mul, pow_mul', pow_three_eq_one_of_root ζ.2, one_pow]), map_smul]
    interval_cases i % 3 <;> simp [e, Taft.g, Taft.x, pow_two]
  have hc := congrArg e hx
  rw [map_sum, map_zero, Finset.sum_congr rfl fun i _ => he i, ← Finset.sum_filter,
    Finset.sum_const, nsmul_one] at hc
  exact (Finset.card_pos.mpr ⟨0, by simp [hn]⟩).ne' (Nat.cast_eq_zero.mp hc)

variable (hS : Function.Bijective (antipode R : Taft ζ → Taft ζ))

/-- The even negative powers of the antipode of the Taft algebra scale `x`. -/
theorem symm_pow_taft (i : ℕ) :
    ((LinearEquiv.ofBijective _ hS).symm.toLinearMap : Module.End R (Taft ζ)) ^ (2 * i) =
      (Taft.scaleHom ζ 1 (((ζ : R) ^ 2) ^ i) (one_pow 3)).toLinearMap := by
  obtain ⟨φ, hφ⟩ := exists_algHom_symm_antipode_pow hS i
  rw [← hφ]
  congr 1
  have h (a : Taft ζ) : φ a = (((LinearEquiv.ofBijective _ hS).symm.toLinearMap :
    Module.End R (Taft ζ)) ^ (2 * i)) a := LinearMap.congr_fun hφ a
  refine Taft.algHom_ext ?_ ?_
  · rw [h, symm_pow_groupLike hS ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩, Taft.scaleHom_g, one_smul]
  · rw [h, Taft.scaleHom_x, symm_pow_eq_smul hS (q := (ζ : R)) (r := (ζ : R) ^ 2)
      (by rw [Taft.antipode_antipode_eq, Taft.scaleHom_x])
      (by rw [pow_two, mul_assoc, Taft.root_mul_root_mul_root])]

/-- The third twisted power of the monomials `gⁱ` and `gⁱ x`. -/
theorem twisted_three_taft :
    let T := twistedSweedlerPower R (Taft ζ) hS 3
    T 1 = 1 ∧ T (Taft.g ζ) = 1 ∧ T (Taft.g ζ ^ 2) = 1 ∧
      T (Taft.x ζ) = (1 + (ζ : R) ^ 2 • Taft.g ζ + (ζ : R) • Taft.g ζ ^ 2) * Taft.x ζ ∧
      T (Taft.g ζ * Taft.x ζ) =
        (ζ : R) ^ 2 • ((1 + (ζ : R) • Taft.g ζ + (ζ : R) ^ 2 • Taft.g ζ ^ 2) * Taft.x ζ) ∧
      T (Taft.g ζ ^ 2 * Taft.x ζ) =
        (ζ : R) • ((1 + Taft.g ζ + Taft.g ζ ^ 2) * Taft.x ζ) := by
  intro T
  have hg : IsGroupLikeElem R (Taft.g ζ) := ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩
  have h2 (a : Taft ζ) : T a = LinearMap.mul' R _ (TensorProduct.map
      (twistedSweedlerPower R (Taft ζ) hS 2)
        (Taft.scaleHom ζ 1 (((ζ : R) ^ 2) ^ 2) (one_pow 3)).toLinearMap (comul a)) :=
    (twisted_succ hS 2 a).trans (by rw [symm_pow_taft])
  have h1 (a : Taft ζ) : twistedSweedlerPower R (Taft ζ) hS 2 a =
      LinearMap.mul' R _ (TensorProduct.map (twistedSweedlerPower R (Taft ζ) hS 1)
        (Taft.scaleHom ζ 1 (((ζ : R) ^ 2) ^ 1) (one_pow 3)).toLinearMap (comul a)) :=
    (twisted_succ hS 1 a).trans (by rw [symm_pow_taft])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (twisted_groupLike hS .one 3).trans (one_pow 3)
  · exact (twisted_groupLike hS hg 3).trans (Taft.g_pow_three ζ)
  · refine (twisted_groupLike hS hg.pow 3).trans ?_
    rw [← pow_mul, pow_mul', Taft.g_pow_three, one_pow]
  all_goals
    rw [h2]
    simp only [Bialgebra.comul_mul, Taft.comul_g, Taft.comul_x, pow_two, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, map_add, TensorProduct.map_tmul, mul_one, h1,
      twisted_one, LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul, map_one,
      Taft.scaleHom_g, Taft.scaleHom_x, one_smul]
    ext <;> simp [Taft.g, Taft.x, mul_assoc, Taft.root_mul_root_mul_root]

/-- The third twisted power differs from the unit of convolution by a map of square zero. -/
theorem sq_eq_zero_taft :
    (toConv (twistedSweedlerPower R (Taft ζ) hS 3) - 1) *
      (toConv (twistedSweedlerPower R (Taft ζ) hS 3) - 1) = 0 := by
  obtain ⟨t1, tg, tgg, tx, tgx, tggx⟩ := twisted_three_taft ζ hS
  let N : Taft ζ →ₗ[R] Taft ζ := (toConv (twistedSweedlerPower R (Taft ζ) hS 3) - 1).ofConv
  have hN (a : Taft ζ) : N a = twistedSweedlerPower R (Taft ζ) hS 3 a -
      counit (R := R) a • (1 : Taft ζ) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    rfl
  have h (a : Taft ζ) : ((toConv (twistedSweedlerPower R (Taft ζ) hS 3) - 1) *
      (toConv (twistedSweedlerPower R (Taft ζ) hS 3) - 1)).ofConv a =
      LinearMap.mul' R _ (TensorProduct.map N N (comul a)) := rfl
  have n1 : N 1 = 0 := by simp [hN, t1]
  have ng : N (Taft.g ζ) = 0 := by simp [hN, tg]
  have ngg : N (Taft.g ζ * Taft.g ζ) = 0 := by
    rw [← pow_two, hN, tgg]
    simp
  have hg3 : Taft.g ζ * (Taft.g ζ * Taft.g ζ) = 1 := by
    rw [← Taft.g_pow_three ζ, pow_succ', pow_two]
  have hg3' (a : Taft ζ) : Taft.g ζ * (Taft.g ζ * (Taft.g ζ * a)) = a := by
    rw [← mul_assoc (Taft.g ζ) (Taft.g ζ) a, ← mul_assoc, hg3, one_mul]
  have hz := ζ.2
  have p1 : N (Taft.g ζ * Taft.x ζ) * N (Taft.x ζ) = 0 := by
    simp only [hN, tgx, tx, Bialgebra.counit_mul, Taft.counit_x, mul_zero, zero_smul, sub_zero]
    ext <;> simp [Taft.g, Taft.x, pow_two] <;> grind
  have p2 : N (Taft.g ζ * (Taft.g ζ * Taft.x ζ)) * N (Taft.g ζ * Taft.x ζ) = 0 := by
    simp only [← mul_assoc, ← pow_two, hN, tgx, tggx, Bialgebra.counit_mul, Taft.counit_x, mul_zero,
      zero_smul, sub_zero]
    ext <;> simp [Taft.g, Taft.x, pow_two] <;> grind
  have p3 : N (Taft.x ζ) * N (Taft.g ζ * (Taft.g ζ * Taft.x ζ)) = 0 := by
    simp only [← mul_assoc, ← pow_two, hN, tx, tggx, Bialgebra.counit_mul, Taft.counit_x, mul_zero,
      zero_smul, sub_zero]
    ext <;> simp [Taft.g, Taft.x, pow_two] <;> grind
  refine WithConv.ext (Taft.linearMap_ext ζ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals
    rw [h]
    simp only [Bialgebra.comul_mul, Bialgebra.comul_one, Taft.comul_g, Taft.comul_x, pow_two,
      mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, map_add, TensorProduct.map_tmul,
      mul_one, one_mul, Algebra.TensorProduct.one_def, LinearMap.mul'_apply, mul_assoc, hg3, hg3',
      Taft.x_mul_g, map_smul, smul_mul_assoc, mul_smul_comm, p1, p2, p3, n1, ng, ngg,
      mul_zero, zero_mul, smul_zero, add_zero]
    try rfl

/-- The twisted powers of the Taft algebra whose index is a multiple of three. -/
theorem twisted_three_mul_taft (k : ℕ) :
    toConv (twistedSweedlerPower R (Taft ζ) hS (3 * k)) =
      1 + (k : R) • (toConv (twistedSweedlerPower R (Taft ζ) hS 3) - 1) := by
  induction k with
  | zero => simp [twistedSweedlerPower]
  | succ k ih =>
    have hid : ((LinearEquiv.ofBijective _ hS).symm.toLinearMap : Module.End R (Taft ζ)) ^
        (2 * (3 * k)) = LinearMap.id := by
      rw [symm_pow_taft]
      refine congrArg AlgHom.toLinearMap (Taft.algHom_ext (f' := AlgHom.id R (Taft ζ)) ?_ ?_)
      · simp
      · rw [Taft.scaleHom_x, pow_mul, ← pow_mul (ζ : R), pow_mul', pow_three_eq_one_of_root ζ.2]
        simp
    rw [mul_add_one, twistedSweedlerPower_add, hid, LinearMap.id_comp, ih]
    have h := sq_eq_zero_taft ζ hS
    generalize toConv (twistedSweedlerPower R (Taft ζ) hS 3) = T at h ⊢
    obtain ⟨N, rfl⟩ : ∃ N, T = 1 + N := ⟨T - 1, by abel⟩
    rw [add_sub_cancel_left] at h ⊢
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, h, smul_zero, add_zero, Nat.cast_succ,
      add_smul, one_smul]
    abel

/-- The twisted powers of `x` whose index is a multiple of three. -/
theorem twisted_three_mul_taft_x (k : ℕ) :
    twistedSweedlerPower R (Taft ζ) hS (3 * k) (Taft.x ζ) =
      (k : R) • ((1 + (ζ : R) ^ 2 • Taft.g ζ + (ζ : R) • Taft.g ζ ^ 2) * Taft.x ζ) := by
  have h1 : (1 : WithConv (Taft ζ →ₗ[R] Taft ζ)).ofConv (Taft.x ζ) = 0 :=
    (congrArg (algebraMap R (Taft ζ)) (Taft.counit_x ζ)).trans (map_zero _)
  rw [← (twisted_three_taft ζ hS).2.2.2.1]
  refine (LinearMap.congr_fun (congrArg ofConv (twisted_three_mul_taft ζ hS k)) (Taft.x ζ)).trans ?_
  change (1 : WithConv (Taft ζ →ₗ[R] Taft ζ)).ofConv (Taft.x ζ) + (k : R) •
    (twistedSweedlerPower R (Taft ζ) hS 3 (Taft.x ζ) -
      (1 : WithConv (Taft ζ →ₗ[R] Taft ζ)).ofConv (Taft.x ζ)) = _
  rw [h1, zero_add, sub_zero]

/-- **The example of Etingof and Gelaki.** The twisted powers of the skew-primitive element `x` of
the Taft algebra are `∑ ζ⁻ⁱ gⁱ x`, and they decide the exponent: it divides `n` exactly if the power
of index `n` of `x` vanishes.  Over a ring of characteristic `c` the exponent is `3 c`, so it is
infinite in characteristic zero. -/
theorem twistedExponent_taft_powers [Nontrivial R] :
    (∀ n, twistedSweedlerPower R (Taft ζ) hS n (Taft.x ζ) =
        ∑ i ∈ Finset.range n, ((ζ : R) ^ 2) ^ i • (Taft.g ζ ^ i * Taft.x ζ)) ∧
      (∀ n, twistedExponent R (Taft ζ) hS ∣ n ↔
        twistedSweedlerPower R (Taft ζ) hS n (Taft.x ζ) = 0) ∧
      twistedExponent R (Taft ζ) hS = 3 * ringChar R := by
  have hg : IsGroupLikeElem R (Taft.g ζ) := ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩
  have hpow (n : ℕ) := twisted_skewPrimitive hS hg (Taft.comul_x ζ) (Taft.counit_x ζ)
    (q := (ζ : R)) (r := (ζ : R) ^ 2) (by rw [Taft.antipode_antipode_eq, Taft.scaleHom_x])
    (by rw [pow_two, mul_assoc, Taft.root_mul_root_mul_root]) n
  have h1 : twistedExponent R (Taft ζ) hS ∣ 3 * ringChar R := by
    refine (twistedExponent_dvd_iff hS).2 fun a => ?_
    have h := twisted_three_mul_taft ζ hS (ringChar R)
    rw [ringChar.Nat.cast_ringChar, zero_smul, add_zero] at h
    exact (LinearMap.congr_fun (congrArg ofConv h) a).trans
      (Algebra.algebraMap_eq_smul_one (counit (R := R) a))
  have h2 (n : ℕ) (h : twistedSweedlerPower R (Taft ζ) hS n (Taft.x ζ) = 0) :
      3 * ringChar R ∣ n := by
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
      ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), (Nat.div_add_mod n 3).symm⟩
    have hp (i : ℕ) : ((ζ : R) ^ 2) ^ (3 * k + i) • (Taft.g ζ ^ (3 * k + i) * Taft.x ζ) =
        ((ζ : R) ^ 2) ^ i • (Taft.g ζ ^ i * Taft.x ζ) := by
      rw [pow_add, pow_add, pow_mul (Taft.g ζ), Taft.g_pow_three, one_pow, one_mul,
        pow_mul _ 3, ← pow_mul (ζ : R) 2, pow_mul', pow_three_eq_one_of_root ζ.2, one_pow, one_pow,
        one_mul]
    rw [hpow, Finset.sum_range_add, ← hpow, twisted_three_mul_taft_x,
      Finset.sum_congr rfl fun i _ => hp i] at h
    have h0 := congrArg (fun a : Taft ζ => a.c1.c0) h
    obtain rfl : r = 0 := by
      by_contra hr0
      have hr' : r = 1 ∨ r = 2 := by omega
      have h0' : (k : R) + 1 = 0 := by
        rcases hr' with rfl | rfl <;>
          simpa [Taft.g, Taft.x, pow_two, Finset.sum_range_succ] using h0
      have h2 : (k : R) * ζ = 0 := by
        have h2 := congrArg (fun a : Taft ζ => a.c1.c2) h
        rcases hr' with rfl | rfl <;>
          simpa [Taft.g, Taft.x, pow_two, Finset.sum_range_succ] using h2
      refine one_ne_zero (α := R) ?_
      linear_combination ζ.2 - ((ζ : R) + 1) * ((ζ : R) * h0' - h2)
    exact mul_dvd_mul_left 3 (ringChar.dvd (by simpa [Taft.g, Taft.x, pow_two] using h0))
  have h3 (n : ℕ) (h : twistedExponent R (Taft ζ) hS ∣ n) :
      twistedSweedlerPower R (Taft ζ) hS n (Taft.x ζ) = 0 := by
    rw [(twistedExponent_dvd_iff hS).1 h, Taft.counit_x, zero_smul]
  exact ⟨hpow, fun n => ⟨h3 n, fun h => h1.trans (h2 n h)⟩,
    Nat.dvd_antisymm h1 (h2 _ (h3 _ dvd_rfl))⟩

end Taft

end Hopf.TwistedExponentSanity
