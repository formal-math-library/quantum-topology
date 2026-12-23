import Canon.TensorCat.TopologicalSpin
import Canon.Lemmas.Complex.ExpRat
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.PointedSimples
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.TwistFiniteOrder
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricModularData

/-!
# Tests of the topological spin
-/

namespace TensorCat

namespace TopologicalSpinSanity

open CategoryTheory MonoidalCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The spin does not depend on the rational number chosen: every rational `q` with
`θ_a = e^{2πi q}` has the spin as its class. -/
theorem topologicalSpin_eq_mk_of_twistScalar_eq {a : C} {q : ℚ}
    (h : twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * q)) :
    topologicalSpin θ a = QuotientAddGroup.mk q := by
  have hex : ∃ r : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r) := ⟨q, h⟩
  unfold topologicalSpin
  rw [dif_pos hex]
  exact (Complex.exp_two_pi_I_mul_ratCast_eq_iff _ _).1 (hex.choose_spec.symm.trans h)

/-- When the twist of `a` is a root of unity, a rational `q` represents the spin exactly when
`θ_a = e^{2πi q}`: the spin and the twist determine each other. -/
theorem topologicalSpin_eq_mk_iff {a : C}
    (hex : ∃ r : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r)) (q : ℚ) :
    topologicalSpin θ a = QuotientAddGroup.mk q ↔
      twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * q) := by
  obtain ⟨r, hr⟩ := hex
  rw [topologicalSpin_eq_mk_of_twistScalar_eq θ hr, hr, Complex.exp_two_pi_I_mul_ratCast_eq_iff]

/-- The default: the spin is `0` when the twist scalar is `e^{2πi q}` for no rational `q`. -/
theorem topologicalSpin_eq_zero_of_forall_ne {a : C}
    (h : ∀ q : ℚ, twistScalar ℂ θ a ≠ Complex.exp (2 * Real.pi * Complex.I * q)) :
    topologicalSpin θ a = 0 := by
  unfold topologicalSpin
  rw [dif_neg]
  rintro ⟨q, hq⟩
  exact h q hq

/-- Isomorphic objects have the same spin. -/
theorem topologicalSpin_eq_of_iso {a b : C} (e : a ≅ b) :
    topologicalSpin θ a = topologicalSpin θ b := by
  unfold topologicalSpin
  rw [twistScalar_eq_of_iso ℂ θ e]

/-- A multiple `n h_a` of the spin vanishes in `ℚ/ℤ` exactly when `θ_a ^ n = 1`. -/
theorem nsmul_topologicalSpin_eq_zero_iff {a : C}
    (hex : ∃ r : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r)) (n : ℕ) :
    n • topologicalSpin θ a = 0 ↔ twistScalar ℂ θ a ^ n = 1 := by
  obtain ⟨r, hr⟩ := hex
  rw [topologicalSpin_eq_mk_of_twistScalar_eq θ hr, hr, Complex.exp_two_pi_I_mul_ratCast_pow,
    ← Complex.exp_two_pi_I_mul_ratCast_zero, Complex.exp_two_pi_I_mul_ratCast_eq_iff]
  rfl

/-- The order of the spin in `ℚ/ℤ` is the order of the twist, a root of unity. -/
theorem addOrderOf_topologicalSpin {a : C}
    (hex : ∃ r : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r)) :
    addOrderOf (topologicalSpin θ a) = orderOf (twistScalar ℂ θ a) := by
  obtain ⟨r, hr⟩ := hex
  rw [topologicalSpin_eq_mk_of_twistScalar_eq θ hr, hr, Complex.orderOf_exp_two_pi_I_mul_ratCast]

/-- Two objects whose twists are roots of unity have the same spin exactly when they have the
same twist. -/
theorem topologicalSpin_eq_iff_twistScalar_eq {a b : C}
    (ha : ∃ r : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r))
    (hb : ∃ r : ℚ, twistScalar ℂ θ b = Complex.exp (2 * Real.pi * Complex.I * r)) :
    topologicalSpin θ a = topologicalSpin θ b ↔ twistScalar ℂ θ a = twistScalar ℂ θ b := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  rw [topologicalSpin_eq_mk_of_twistScalar_eq θ hr, topologicalSpin_eq_mk_of_twistScalar_eq θ hs,
    hr, hs, Complex.exp_two_pi_I_mul_ratCast_eq_iff]

end General

section Premodular

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Inside the source's domain the default is never used: in a pre-modular category over `ℂ`
the twist of a simple object is `e^{2πi q}` for a rational `q` (Vafa's theorem), and `q`
represents the spin of a simple object `a` exactly when `θ_a = e^{2πi q} id_a`. -/
theorem topologicalSpin_eq_mk_iff_of_isPremodular (hθ : IsPremodular ℂ θ) (a : C) [Simple a]
    (q : ℚ) :
    topologicalSpin θ a = QuotientAddGroup.mk q ↔
      θ.hom.app a = Complex.exp (2 * Real.pi * Complex.I * q) • 𝟙 a := by
  have := hθ.1
  have ha : Function.Bijective (algebraMap ℂ (End a)) :=
    IsLocallyFinite.bijective_algebraMap_end ℂ a
  obtain ⟨c, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out a inferInstance
  have hex : ∃ r : ℚ, twistScalar ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r) := by
    rw [twistScalar_eq_of_iso ℂ θ e]
    exact Complex.exists_rat_eq_exp_two_pi_I_mul_of_isOfFinOrder
      (hθ.isOfFinOrder_twistScalar ℂ c)
  rw [topologicalSpin_eq_mk_iff θ hex]
  constructor
  · intro h
    rw [← h, twistScalar_smul_id ℂ θ ha]
  · intro h
    rw [twistScalar, h]
    exact endScalar_smul_id ℂ (id_ne_zero_of_bijective_algebraMap ha) _

/-- In a pre-modular category every simple object has a spin of finite order, the order of its
twist. -/
theorem addOrderOf_topologicalSpin_pos_of_isPremodular (hθ : IsPremodular ℂ θ) (a : C)
    [Simple a] : 0 < addOrderOf (topologicalSpin θ a) ∧
      addOrderOf (topologicalSpin θ a) = orderOf (twistScalar ℂ θ a) := by
  have := hθ.1
  obtain ⟨c, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out a inferInstance
  have hfin : IsOfFinOrder (twistScalar ℂ θ a) := by
    rw [twistScalar_eq_of_iso ℂ θ e]
    exact hθ.isOfFinOrder_twistScalar ℂ c
  have h := addOrderOf_topologicalSpin θ
    (Complex.exists_rat_eq_exp_two_pi_I_mul_of_isOfFinOrder hfin)
  exact ⟨h ▸ hfin.orderOf_pos, h⟩

/-- The vacuum has spin `0`. -/
theorem topologicalSpin_unit_of_isPremodular (hθ : IsPremodular ℂ θ) :
    topologicalSpin θ (𝟙_ C) = 0 := by
  have := hθ.1
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have h := topologicalSpin_eq_mk_of_twistScalar_eq θ (a := 𝟙_ C) (q := 0)
    (by rw [hθ.2.1.twistScalar_unit ℂ (id_nonzero _), Complex.exp_two_pi_I_mul_ratCast_zero])
  exact h

/-- An anyon and its antiparticle have the same spin. -/
theorem topologicalSpin_rightDual_of_isPremodular (hθ : IsPremodular ℂ θ) (a : C) [Simple a] :
    topologicalSpin θ (aᘁ : C) = topologicalSpin θ a := by
  have := hθ.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  unfold topologicalSpin
  rw [hθ.2.twistScalar_rightDual ℂ (IsLocallyFinite.bijective_algebraMap_end ℂ a)]

/-- The Ising anyons: in a ribbon fusion category over `ℂ` with a fermion `f` (a simple object of
dimension `1` and twist `-1`, not the vacuum) and a simple object `σ` with `σ ⊗ σ ≅ 𝟙 ⊕ f` and
`dim(σ)^2 = 2`, the fermion has spin `1/2` and the spin of `σ` is an odd multiple of `1/16`:
`8 h_σ = 1/2`. -/
theorem topologicalSpin_of_tensor_self_iso [IsFusion ℂ C] (hθ : IsTwist θ) {f σ : C}
    [Simple f] [Simple σ] (hne : IsEmpty (f ≅ 𝟙_ C)) (hdf : ribbonScalarDim ℂ θ f = 1)
    (htf : twistScalar ℂ θ f = -1) (hd : ribbonScalarDim ℂ θ σ ^ 2 = 2)
    (b : Limits.BinaryBicone (𝟙_ C) f) (hb : b.IsBilimit) (i : σ ⊗ σ ≅ b.pt) :
    topologicalSpin θ f = QuotientAddGroup.mk (1 / 2 : ℚ) ∧
      8 • topologicalSpin θ σ = QuotientAddGroup.mk (1 / 2 : ℚ) := by
  have h8 : twistScalar ℂ θ σ ^ 8 = -1 :=
    twistScalar_pow_eight_of_tensor_self_iso hθ hne hdf htf hd b hb i
  have hfin : IsOfFinOrder (twistScalar ℂ θ σ) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨16, by norm_num, by
      rw [show 16 = 8 * 2 from rfl, pow_mul, h8]
      norm_num⟩
  obtain ⟨r, hr⟩ := Complex.exists_rat_eq_exp_two_pi_I_mul_of_isOfFinOrder hfin
  refine ⟨topologicalSpin_eq_mk_of_twistScalar_eq θ
    (by rw [htf, Complex.exp_two_pi_I_mul_ratCast_half]), ?_⟩
  rw [topologicalSpin_eq_mk_of_twistScalar_eq θ hr]
  refine (Complex.exp_two_pi_I_mul_ratCast_eq_iff (8 • r) (1 / 2)).1 ?_
  rw [← Complex.exp_two_pi_I_mul_ratCast_pow, ← hr, h8, Complex.exp_two_pi_I_mul_ratCast_half]

end Premodular

section Examples

open groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The semion has spin `1/4`, and the vacuum of the semion category has spin `0`. -/
theorem topologicalSpin_semionClass (g : Multiplicative (ZMod 2)) :
    topologicalSpin (VecG.twist VecG.semion) (VecG.semionClass g).out =
      if g = VecG.genTwo then QuotientAddGroup.mk (1 / 4 : ℚ) else 0 := by
  split_ifs with hg
  · exact topologicalSpin_eq_mk_of_twistScalar_eq _
      (by rw [VecG.twistScalar_semionClass, if_pos hg, Complex.exp_two_pi_I_mul_ratCast_quarter])
  · exact topologicalSpin_eq_mk_of_twistScalar_eq _ (q := 0)
      (by rw [VecG.twistScalar_semionClass, if_neg hg, Complex.exp_two_pi_I_mul_ratCast_zero])

/-- The spin of the semion is not `3/4`, the spin of its mirror image, nor `1/2` nor `0`: it
has order `4` in `ℚ/ℤ`. -/
theorem topologicalSpin_semionClass_genTwo_ne :
    topologicalSpin (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo).out ≠
        QuotientAddGroup.mk (3 / 4 : ℚ) ∧
      topologicalSpin (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo).out ≠
        QuotientAddGroup.mk (1 / 2 : ℚ) ∧
      topologicalSpin (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo).out ≠ 0 := by
  rw [topologicalSpin_semionClass, if_pos rfl]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (Rat.mk_intCast_div_eq_mk_intCast_div_iff 1 3 (N := 4) (by norm_num)).1
      (by simpa using h)
    omega
  · have := (Rat.mk_intCast_div_eq_mk_intCast_div_iff 1 2 (N := 4) (by norm_num)).1
      (by convert h using 2 <;> norm_num)
    omega
  · have := (Rat.mk_intCast_div_eq_mk_intCast_div_iff 1 0 (N := 4) (by norm_num)).1
      (by simpa using h)
    omega

/-- The toric code: the fermion `ε`, of degree `(1, 1)`, has spin `1/2`; the vacuum and the
bosons `e`, `m` have spin `0`. -/
theorem topologicalSpin_toricClass (x : ZMod 2 × ZMod 2) :
    topologicalSpin (VecG.twist ToricCode.cocycle) (VecG.toricClass x).out =
      if x = (1, 1) then QuotientAddGroup.mk (1 / 2 : ℚ) else 0 := by
  split_ifs with hx
  · exact topologicalSpin_eq_mk_of_twistScalar_eq _
      (by rw [VecG.twistScalar_toricClass, if_pos hx, Complex.exp_two_pi_I_mul_ratCast_half])
  · exact topologicalSpin_eq_mk_of_twistScalar_eq _ (q := 0)
      (by rw [VecG.twistScalar_toricClass, if_neg hx, Complex.exp_two_pi_I_mul_ratCast_zero])

/-- The semion category is modular, the twist of the semion is `i = e^{2πi/4}`, and the spin of
the semion is `1/4`. -/
theorem isModular_semion_and_topologicalSpin_eq :
    IsModular ℂ (VecG.twist VecG.semion) ∧
      twistScalar ℂ (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo).out = Complex.I ∧
      topologicalSpin (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo).out =
        QuotientAddGroup.mk (1 / 4 : ℚ) :=
  ⟨VecG.isModular_semion, by rw [VecG.twistScalar_semionClass, if_pos rfl], by
    rw [topologicalSpin_semionClass, if_pos rfl]⟩

/-- The toric code is modular, the twist of its fermion `ε` is `-1 = e^{2πi/2}`, and the spin
of `ε` is `1/2`. -/
theorem isModular_toricCode_and_topologicalSpin_eq :
    IsModular ℂ (VecG.twist ToricCode.cocycle) ∧
      twistScalar ℂ (VecG.twist ToricCode.cocycle) (VecG.toricClass (1, 1)).out = -1 ∧
      topologicalSpin (VecG.twist ToricCode.cocycle) (VecG.toricClass (1, 1)).out =
        QuotientAddGroup.mk (1 / 2 : ℚ) :=
  ⟨VecG.isModular_toricCode, by rw [VecG.twistScalar_toricClass, if_pos rfl],
    topologicalSpin_eq_mk_of_twistScalar_eq _
      (by rw [VecG.twistScalar_toricClass, if_pos rfl, Complex.exp_two_pi_I_mul_ratCast_half])⟩

/-- Graded vector spaces of an abelian group `G` with an abelian 3-cocycle `(ω, c)`: the spin
of the one-dimensional object of degree `g` is the class of `q` when `c (g, g) = e^{2πi q}`. -/
theorem topologicalSpin_twist_single {G : Type} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G ℂˣ) (g : G) {q : ℚ}
    (h : ((ζ.1.2 g g : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * q)) :
    topologicalSpin (VecG.twist ζ) (VecG.single ℂ (toCocycle ζ) g) = QuotientAddGroup.mk q :=
  topologicalSpin_eq_mk_of_twistScalar_eq _ (by rw [VecG.twistScalar_twist_single, h])

/-- The cyclic group of order `n` with the abelian 3-cocycle of `ξ = e^{2πi q}`: the class of
degree `a` has spin `a² q`. -/
theorem topologicalSpin_twist_cyclic {n : ℕ} [NeZero n] (ξ : ℂˣ) (h₁ : ξ ^ (2 * n) = 1)
    (h₂ : ξ ^ (n * n) = 1) {q : ℚ} (hξ : (ξ : ℂ) = Complex.exp (2 * Real.pi * Complex.I * q))
    (a : Multiplicative (ZMod n)) :
    topologicalSpin (VecG.twist (cyclic ξ h₁ h₂))
        (VecG.simpleClassEquiv ℂ (toCocycle (cyclic ξ h₁ h₂)) a).out =
      QuotientAddGroup.mk ((a.toAdd.val * a.toAdd.val) • q) :=
  topologicalSpin_eq_mk_of_twistScalar_eq _ (by
    rw [VecG.twistScalar_twist_cyclic, Units.val_pow_eq_pow_val, hξ,
      Complex.exp_two_pi_I_mul_ratCast_pow])

/-- The pointed category of a bicharacter with the automorphism of the identity functor with
scalars `t`: the object `x` has spin the class of `q` when `t (deg x) = e^{2πi q}`. -/
theorem topologicalSpin_autOfUnits {G : Type} [AddCommGroup G] {b : Bicharacter G ℂ}
    (t : G → ℂˣ) (x : Pointed b) {q : ℚ}
    (h : ((t x.deg : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * q)) :
    topologicalSpin (Pointed.autOfUnits (b := b) t) x = QuotientAddGroup.mk q :=
  topologicalSpin_eq_mk_of_twistScalar_eq _ (by rw [Pointed.twistScalar_autOfUnits, h])

/-- Outside the source's domain: for the automorphism `2 · id` of the identity functor, which
is not a twist, the scalar `2` is not a root of unity and the spin is the default `0`. -/
theorem topologicalSpin_autOfUnits_two {G : Type} [AddCommGroup G] {b : Bicharacter G ℂ}
    (x : Pointed b) :
    twistScalar ℂ (Pointed.autOfUnits (b := b) fun _ => Units.mk0 2 two_ne_zero) x = 2 ∧
      topologicalSpin (Pointed.autOfUnits (b := b) fun _ => Units.mk0 2 two_ne_zero) x = 0 := by
  have h2 : twistScalar ℂ (Pointed.autOfUnits (b := b) fun _ => Units.mk0 2 two_ne_zero) x = 2 := by
    rw [Pointed.twistScalar_autOfUnits, Units.val_mk0]
  refine ⟨h2, topologicalSpin_eq_zero_of_forall_ne _ fun q hq => ?_⟩
  have h := congrArg norm hq
  rw [h2, Complex.norm_exp_two_pi_I_mul_ratCast] at h
  norm_num at h

end Examples

end TopologicalSpinSanity

end TensorCat
