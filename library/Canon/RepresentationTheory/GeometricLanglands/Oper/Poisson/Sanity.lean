import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open scoped TensorProduct Quaternion

namespace FlatDeformation

variable {A A₀ : Type*} [Ring A] [Ring A₀]

/-- The bracket computed from any lifts `x, y` of `z, z'` and any `c` with `hc = [x, y]`. -/
theorem hayashiBracket_eq_of_lift (D : FlatDeformation A A₀) (z z' : Subring.center A₀)
    (x y c : A) (hx : D.π x = z) (hy : D.π y = z') (hc : x * y - y * x = D.h * c) :
    D.hayashiBracket z z' = D.π c := by
  unfold hayashiBracket hayashiDerivation
  generalize_proofs hs hex
  have hL : D.π (Function.surjInv hs (z : A₀)) = z := Function.surjInv_eq hs _
  have hL' : D.π (Function.surjInv hs (z' : A₀)) = z' := Function.surjInv_eq hs _
  generalize Function.surjInv hs (z : A₀) = L at hex hL
  generalize Function.surjInv hs (z' : A₀) = L' at hex hL'
  obtain ⟨m, hm⟩ := (D.π_eq_zero_iff (L - x)).1 (by rw [map_sub, hL, hx, sub_self])
  obtain ⟨m', hm'⟩ := (D.π_eq_zero_iff (L' - y)).1 (by rw [map_sub, hL', hy, sub_self])
  obtain rfl : L = x + D.h * m := sub_eq_iff_eq_add'.1 hm
  obtain rfl : L' = y + D.h * m' := sub_eq_iff_eq_add'.1 hm'
  have hcomm : ∀ a, Commute D.h a := D.h_mul_comm
  have e1 : x * (D.h * m') = D.h * (x * m') := ((hcomm x).left_comm m').symm
  have e2 : y * (D.h * m) = D.h * (y * m) := ((hcomm y).left_comm m).symm
  have e3 : m * (D.h * m') = D.h * (m * m') := ((hcomm m).left_comm m').symm
  have e4 : m' * (D.h * m) = D.h * (m' * m) := ((hcomm m').left_comm m).symm
  have key : D.h * hex.choose =
      D.h * (c + (x * m' - m' * x) + (m * y - y * m) + D.h * (m * m' - m' * m)) := by
    rw [← hex.choose_spec]
    simp only [mul_add, add_mul, mul_sub, mul_assoc, e1, e2, e3, e4]
    rw [← hc]
    abel
  have hcancel := D.h_mul_eq_zero
    (hex.choose - (c + (x * m' - m' * x) + (m * y - y * m) + D.h * (m * m' - m' * m)))
    (by rw [mul_sub, key, sub_self])
  rw [sub_eq_zero.1 hcancel]
  have hh : D.π D.h = 0 := (D.π_eq_zero_iff D.h).2 ⟨1, (mul_one _).symm⟩
  simp only [map_add, map_sub, map_mul, hx, hy, hh, zero_mul, add_zero]
  rw [Subring.mem_center_iff.1 z.2 (D.π m'), Subring.mem_center_iff.1 z'.2 (D.π m)]
  simp

end FlatDeformation

/-- The quaternion `a + bi + cj + dk ∈ ℍ[ℤ]`. -/
def quatOfInts (a b c d : ℤ) : ℍ[ℤ] := QuaternionAlgebra.mk a b c d

/-- The quaternion `a + bi + cj + dk ∈ ℍ[𝔽₂]`. -/
def quatOfZMod (a b c d : ZMod 2) : ℍ[ZMod 2] := QuaternionAlgebra.mk a b c d

 @[simp] theorem quatOfInts_re (a b c d : ℤ) : (quatOfInts a b c d).re = a := rfl
 @[simp] theorem quatOfInts_imI (a b c d : ℤ) : (quatOfInts a b c d).imI = b := rfl
 @[simp] theorem quatOfInts_imJ (a b c d : ℤ) : (quatOfInts a b c d).imJ = c := rfl
 @[simp] theorem quatOfInts_imK (a b c d : ℤ) : (quatOfInts a b c d).imK = d := rfl
 @[simp] theorem quatOfZMod_re (a b c d : ZMod 2) : (quatOfZMod a b c d).re = a := rfl
 @[simp] theorem quatOfZMod_imI (a b c d : ZMod 2) : (quatOfZMod a b c d).imI = b :=
  rfl
 @[simp] theorem quatOfZMod_imJ (a b c d : ZMod 2) : (quatOfZMod a b c d).imJ = c :=
  rfl
 @[simp] theorem quatOfZMod_imK (a b c d : ZMod 2) : (quatOfZMod a b c d).imK = d :=
  rfl

/-- Reduction mod 2 of the Lipschitz quaternions, `ℍ[ℤ] → ℍ[𝔽₂]`. -/
def quatMod2 : ℍ[ℤ] →+* ℍ[ZMod 2] where
  toFun q := quatOfZMod q.re q.imI q.imJ q.imK
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] theorem quatMod2_apply (q : ℍ[ℤ]) : quatMod2 q = quatOfZMod q.re q.imI q.imJ q.imK := rfl

/-- `ℍ[𝔽₂]` is commutative (`ij = k = -k = ji` in characteristic 2). -/
theorem quatMod2_comm (x y : ℍ[ZMod 2]) : x * y = y * x := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two] <;> ring

/-- `2 = 0` in `ℍ[𝔽₂]`. -/
theorem quat_two_eq_zero : (2 : ℍ[ZMod 2]) = 0 := by
  rw [← one_add_one_eq_two]; ext <;> simp <;> decide

/-- Inhabitant: the flat family `ℍ[ℤ]` over `ℤ ⊃ 2ℤ` (`h = 2`, central, not a zero divisor) with
commutative special fibre `ℍ[𝔽₂]`; its Hayashi bracket `{i, j} = k` is nonzero
(`hayashiBracket_quaternion`). -/
def quatDeformation : FlatDeformation ℍ[ℤ] ℍ[ZMod 2] where
  h := 2
  h_mul_comm a := (Commute.ofNat_left 2 a).eq
  h_mul_eq_zero a ha := by
    have h0 : a + a = 0 := by rwa [two_mul] at ha
    ext
    · have := congrArg QuaternionAlgebra.re h0; simp at this ⊢; omega
    · have := congrArg QuaternionAlgebra.imI h0; simp at this ⊢; omega
    · have := congrArg QuaternionAlgebra.imJ h0; simp at this ⊢; omega
    · have := congrArg QuaternionAlgebra.imK h0; simp at this ⊢; omega
  π := quatMod2
  π_surjective q := ⟨quatOfInts q.re.val q.imI.val q.imJ.val q.imK.val, by ext <;> simp⟩
  π_eq_zero_iff a := by
    constructor
    · intro ha
      have h1 : ((a.re : ℤ) : ZMod 2) = 0 := congrArg QuaternionAlgebra.re ha
      have h2 : ((a.imI : ℤ) : ZMod 2) = 0 := congrArg QuaternionAlgebra.imI ha
      have h3 : ((a.imJ : ℤ) : ZMod 2) = 0 := congrArg QuaternionAlgebra.imJ ha
      have h4 : ((a.imK : ℤ) : ZMod 2) = 0 := congrArg QuaternionAlgebra.imK ha
      obtain ⟨r1, hr1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h1
      obtain ⟨r2, hr2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
      obtain ⟨r3, hr3⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h3
      obtain ⟨r4, hr4⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h4
      refine ⟨quatOfInts r1 r2 r3 r4, ?_⟩
      simp only [Nat.cast_ofNat] at hr1 hr2 hr3 hr4
      rw [two_mul]
      ext <;> simp <;> omega
    · rintro ⟨b, rfl⟩
      rw [map_mul, map_ofNat, quat_two_eq_zero, zero_mul]

/-- `i, j, k ∈ ℍ[𝔽₂]` and their lifts to `ℍ[ℤ]`. -/
abbrev quatOperI : ℍ[ZMod 2] := quatOfZMod 0 1 0 0
abbrev quatOperJ : ℍ[ZMod 2] := quatOfZMod 0 0 1 0
abbrev quatK : ℍ[ZMod 2] := quatOfZMod 0 0 0 1
abbrev liftI : ℍ[ℤ] := quatOfInts 0 1 0 0
abbrev liftJ : ℍ[ℤ] := quatOfInts 0 0 1 0
abbrev liftK : ℍ[ℤ] := quatOfInts 0 0 0 1

/-- `i` lifts `i`. -/
theorem quatMod2_liftI : quatMod2 liftI = quatOperI := by ext <;> simp
/-- `j` lifts `j`. -/
theorem quatMod2_liftJ : quatMod2 liftJ = quatOperJ := by ext <;> simp

/-- Every element of `ℍ[𝔽₂]` is central. -/
theorem quat_mem_center (x : ℍ[ZMod 2]) : x ∈ Subring.center ℍ[ZMod 2] :=
  Subring.mem_center_iff.2 fun g => quatMod2_comm g x

/-- In the family `ℍ[ℤ] → ℍ[𝔽₂]`, `{i, j} = [i, j]/2 mod 2 = k`, and `k ≠ 0`.
Catalogue: rt-def-hayashi-bracket. -/
theorem hayashiBracket_quaternion :
    quatDeformation.hayashiBracket ⟨quatOperI, quat_mem_center _⟩
        ⟨quatOperJ, quat_mem_center _⟩ = quatK ∧
      quatK ≠ 0 := by
  refine ⟨FlatDeformation.hayashiBracket_eq_of_lift _ _ _ liftI liftJ liftK quatMod2_liftI
    quatMod2_liftJ ?_, ?_⟩
  · show _ = 2 * liftK
    rw [two_mul]
    ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · intro h
    simpa using congrArg QuaternionAlgebra.imK h

/-- Characterisation: the unit is a Casimir, `{1, i} = 0`.
Catalogue: rt-def-hayashi-bracket. -/
theorem hayashiBracket_one_quaternion :
    quatDeformation.hayashiBracket ⟨1, Subring.one_mem _⟩ ⟨quatOperI, quat_mem_center _⟩ = 0 := by
  rw [FlatDeformation.hayashiBracket_eq_of_lift _ _ _ 1 liftI 0 (map_one _) quatMod2_liftI
    (by simp), map_zero]

/-- Degenerate: for commutative `A₀ = ℍ[𝔽₂]` there are no nonzero inner derivations.
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem innerDerivations_quaternion : FlatDeformation.innerDerivations ℍ[ZMod 2] = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨x, rfl⟩
  exact (Submodule.mem_bot _).2 (funext fun a => by simp [quatMod2_comm x a])

/-- Non-instance: for the noncommutative `ℍ[ℤ]`, `ad_i ≠ 0` (`ij − ji = 2k`), so `Int ℍ[ℤ] ≠ 0`.
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem innerDerivations_lipschitz_ne_bot : FlatDeformation.innerDerivations ℍ[ℤ] ≠ ⊥ := by
  intro h
  have hmem : (fun a : ℍ[ℤ] => liftI * a - a * liftI) ∈ FlatDeformation.innerDerivations ℍ[ℤ] :=
    Submodule.subset_span ⟨liftI, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  have := congrArg QuaternionAlgebra.imK (congrFun hmem liftJ)
  simp [Quaternion.imK_mul] at this

/-- Degenerate: `φ(1) = 0` (the unit is a Casimir), in any flat family.
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem outerHayashi_one {A A₀ : Type*} [Ring A] [Ring A₀] (D : FlatDeformation A A₀) :
    D.outerHayashi 1 = 0 :=
  D.outerHayashiDerivation.map_one_eq_zero

/-- Characterisation: `D_x(z') = {z, z'}` for ANY lift `x` of the central `z`.
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem hayashiDerivation_eq_hayashiBracket {A A₀ : Type*} [Ring A] [Ring A₀]
    (D : FlatDeformation A A₀) (z z' : Subring.center A₀) (x : A) (hx : D.π x = z) :
    D.hayashiDerivation x (hx ▸ z.2) z' = D.hayashiBracket z z' := by
  unfold FlatDeformation.hayashiDerivation
  generalize_proofs p q
  exact (FlatDeformation.hayashiBracket_eq_of_lift D z z' x _ q.choose hx
    (Function.surjInv_eq p _) q.choose_spec).symm

/-- `φ(i) ≠ 0` in `Der/Int` for `ℍ[ℤ] → ℍ[𝔽₂]` (`D_i(j) = k`).
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem outerHayashi_quaternion_ne_zero :
    quatDeformation.outerHayashi ⟨quatOperI, quat_mem_center _⟩ ≠ 0 := by
  intro h
  unfold FlatDeformation.outerHayashi at h
  rw [Submodule.Quotient.mk_eq_zero, innerDerivations_quaternion, Submodule.mem_bot] at h
  exact hayashiBracket_quaternion.2 (hayashiBracket_quaternion.1.symm.trans (congrFun h quatOperJ))

/-- Characterisation: `Φ(dz) = φ(z)`.
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem hayashiKaehler_D {A A₀ : Type*} [Ring A] [Ring A₀] (D : FlatDeformation A A₀)
    (z : Subring.center A₀) :
    D.hayashiKaehler (KaehlerDifferential.D ℤ _ z) = D.outerHayashi z :=
  D.outerHayashiDerivation.liftKaehlerDifferential_comp_D z

/-- `Φ(di) = φ(i) ≠ 0` for `ℍ[ℤ] → ℍ[𝔽₂]`; and degenerate: `Φ(d1) = 0`.
Catalogue: rt-con-canonical-lie-algebroid-morphism-z-der-int. -/
theorem hayashiKaehler_quaternion :
    quatDeformation.hayashiKaehler (KaehlerDifferential.D ℤ _ ⟨quatOperI, quat_mem_center _⟩) ≠ 0 ∧
      quatDeformation.hayashiKaehler (KaehlerDifferential.D ℤ _ 1) = 0 := by
  rw [hayashiKaehler_D, hayashiKaehler_D, outerHayashi_one]
  exact ⟨outerHayashi_quaternion_ne_zero, rfl⟩

section Cotangent

open MvPolynomial

/-- The Poisson bracket `{f, g} = ∂ₓf ∂_y g − ∂_y f ∂ₓ g` on `ℚ[x, y]`. -/
def planeBracket : MvPolynomial (Fin 2) ℚ →+ MvPolynomial (Fin 2) ℚ →+ MvPolynomial (Fin 2) ℚ :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk'
    (fun g => pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)
    fun g g' => by simp only [map_add]; ring)
    fun f f' => AddMonoidHom.ext fun g => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add]; ring

theorem planeBracket_apply (f g : MvPolynomial (Fin 2) ℚ) :
    planeBracket f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := rfl

/-- Leibniz in the first slot. -/
theorem planeBracket_leibniz_left (u v w : MvPolynomial (Fin 2) ℚ) :
    planeBracket (u * v) w = u * planeBracket v w + v * planeBracket u w := by
  simp only [planeBracket_apply, Derivation.leibniz, smul_eq_mul]; ring

/-- Leibniz in the second slot. -/
theorem planeBracket_leibniz_right (w u v : MvPolynomial (Fin 2) ℚ) :
    planeBracket w (u * v) = u * planeBracket w v + v * planeBracket w u := by
  simp only [planeBracket_apply, Derivation.leibniz, smul_eq_mul]; ring

/-- The ideal `I = (x)`. -/
abbrev idealX : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0}

/-- `I = (x)` is closed under the bracket. -/
theorem idealX_closed : ∀ a ∈ idealX, ∀ b ∈ idealX, planeBracket a b ∈ idealX := by
  intro a ha b hb
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  refine Ideal.mem_span_singleton'.2
    ⟨(pderiv 0 f * X 0 + f) * pderiv 1 g - pderiv 1 f * (pderiv 0 g * X 0 + g), ?_⟩
  simp [planeBracket_apply, pderiv_X]
  ring

theorem X0_mem_idealX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ idealX := Ideal.subset_span rfl

theorem X0X1_mem_idealX : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ∈ idealX :=
  Ideal.mul_mem_right _ _ X0_mem_idealX

/-- The anchor of `[x] ∈ I/I²` sends `ȳ ∈ ℚ[x, y]/(x)` to `{x, y} = 1`.
Catalogue: rt-con-lie-algebroid-i-i-z-g. -/
theorem cotangentAnchor_plane :
    idealX.cotangentAnchor planeBracket planeBracket_leibniz_left planeBracket_leibniz_right
      idealX_closed (idealX.toCotangent ⟨X 0, X0_mem_idealX⟩) (Ideal.Quotient.mk idealX (X 1)) =
      1 := by
  unfold Ideal.cotangentAnchor
  show Ideal.Quotient.mk idealX (planeBracket _ _) = 1
  set x := Function.surjInv (f := ⇑idealX.toCotangent) idealX.toCotangent_surjective
    (idealX.toCotangent ⟨X 0, X0_mem_idealX⟩) with hxdef
  set y := Function.surjInv (f := ⇑(Ideal.Quotient.mk idealX)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk idealX (X 1)) with hydef
  have hx : idealX.toCotangent x = idealX.toCotangent ⟨X 0, X0_mem_idealX⟩ :=
    Function.surjInv_eq _ _
  have hy : Ideal.Quotient.mk idealX y = Ideal.Quotient.mk idealX (X 1) := Function.surjInv_eq _ _
  rw [Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hy
  obtain ⟨g, hg⟩ := hx
  obtain ⟨g', hg'⟩ := hy
  have ex : (x : MvPolynomial (Fin 2) ℚ) = X 0 + g * X 0 ^ 2 := by rw [hg]; simp
  have ey : y = X 1 + g' * X 0 := by rw [hg']; simp
  rw [← map_one (Ideal.Quotient.mk idealX), Ideal.Quotient.eq, ex, ey, Ideal.mem_span_singleton']
  refine ⟨pderiv 1 g' + (pderiv 0 g * X 0 + 2 * g) * (1 + pderiv 1 g' * X 0) -
    pderiv 1 g * X 0 * (pderiv 0 g' * X 0 + g'), ?_⟩
  simp [planeBracket_apply, pderiv_X]
  ring

/-- `[[x], [xy]] = [{x, xy}] = [x]` in `I/I²`, and `[x] ≠ 0` (`x ∉ I² = (x²)`).
Catalogue: rt-con-lie-algebroid-i-i-z-g. -/
theorem cotangentBracket_plane :
    idealX.cotangentBracket planeBracket planeBracket_leibniz_left planeBracket_leibniz_right
        idealX_closed (idealX.toCotangent ⟨X 0, X0_mem_idealX⟩)
        (idealX.toCotangent ⟨X 0 * X 1, X0X1_mem_idealX⟩) =
      idealX.toCotangent ⟨X 0, X0_mem_idealX⟩ ∧ idealX.toCotangent ⟨X 0, X0_mem_idealX⟩ ≠ 0 := by
  constructor
  · unfold Ideal.cotangentBracket
    set x := Function.surjInv (f := ⇑idealX.toCotangent) idealX.toCotangent_surjective
      (idealX.toCotangent ⟨X 0, X0_mem_idealX⟩) with hxdef
    set y := Function.surjInv (f := ⇑idealX.toCotangent) idealX.toCotangent_surjective
      (idealX.toCotangent ⟨X 0 * X 1, X0X1_mem_idealX⟩) with hydef
    have hx : idealX.toCotangent x = idealX.toCotangent ⟨X 0, X0_mem_idealX⟩ :=
      Function.surjInv_eq _ _
    have hy : idealX.toCotangent y = idealX.toCotangent ⟨X 0 * X 1, X0X1_mem_idealX⟩ :=
      Function.surjInv_eq _ _
    rw [Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx hy
    rw [Ideal.toCotangent_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    obtain ⟨g, hg⟩ := hx
    obtain ⟨g', hg'⟩ := hy
    have ex : (x : MvPolynomial (Fin 2) ℚ) = X 0 + g * X 0 ^ 2 := by rw [hg]; simp
    have ey : (y : MvPolynomial (Fin 2) ℚ) = X 0 * X 1 + g' * X 0 ^ 2 := by rw [hg']; simp
    refine ⟨pderiv 1 g' + (2 * g + pderiv 0 g * X 0) * (1 + pderiv 1 g' * X 0) -
      pderiv 1 g * (X 1 + 2 * g' * X 0 + pderiv 0 g' * X 0 ^ 2), ?_⟩
    dsimp only
    rw [ex, ey]
    simp [planeBracket_apply, pderiv_X]
    ring
  · rw [Ne, Ideal.toCotangent_eq_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    rintro ⟨a, ha⟩
    have := congrArg (fun p => MvPolynomial.eval 0 (pderiv 0 p)) ha
    simp [pderiv_X] at this

end Cotangent

/-- Degenerate: the zero bracket `β = 0` induces the zero bracket on `I/I²`.
Catalogue: rt-con-lie-algebroid-i-i-z-g. -/
theorem cotangentBracket_zero_bracket {Z : Type*} [CommRing Z] (I : Ideal Z)
    (x y : I.Cotangent) :
    I.cotangentBracket 0 (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) x y = 0 := by
  unfold Ideal.cotangentBracket
  exact map_zero I.toCotangent

/-- Degenerate: the zero bracket `β = 0` has the zero anchor.
Catalogue: rt-con-lie-algebroid-i-i-z-g. -/
theorem cotangentAnchor_zero_bracket {Z : Type*} [CommRing Z] (I : Ideal Z) (x : I.Cotangent) :
    I.cotangentAnchor 0 (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      (fun _ _ _ _ => by simp) x = 0 := by
  ext z
  unfold Ideal.cotangentAnchor
  show Ideal.Quotient.mk I ((0 : Z →+ Z →+ Z) _ _) = 0
  simp

/-- For `P = p` linear (`P = ι 1`, `𝔤 = ℚ`) and the constant `η = 1 ⊗ id`,
`P(η) = 1`: `v₀(η) = 1` and `v₁(η) = 0`.
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
theorem invariantCoefficient_linear :
    LieAlgebra.FormalLoopAlgebra.invariantCoefficient ℚ (SymmetricAlgebra.ι ℚ ℚ 1) 0
        ((1 : PowerSeries ℚ) ⊗ₜ (LinearMap.id : Module.Dual ℚ ℚ)) = 1 ∧
      LieAlgebra.FormalLoopAlgebra.invariantCoefficient ℚ (SymmetricAlgebra.ι ℚ ℚ 1) 1
        ((1 : PowerSeries ℚ) ⊗ₜ (LinearMap.id : Module.Dual ℚ ℚ)) = 0 := by
  simp [LieAlgebra.FormalLoopAlgebra.invariantCoefficient,
    LieAlgebra.FormalLoopAlgebra.polynomialSeries, LieAlgebra.FormalLoopAlgebra.dualPairing,
    SymmetricAlgebra.lift_ι_apply, dualTensorHom_apply, HahnSeries.coeff_one]

/-- For the quadratic `P = x · x` and `η = t ⊗ φ`, `P(η) = φ(x)² t²`, so `v₂ = φ(x)²`.
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
theorem invariantCoefficient_sq {k g : Type*} [Field k] [AddCommGroup g] [Module k g] (x : g)
    (φ : Module.Dual k g) :
    LieAlgebra.FormalLoopAlgebra.invariantCoefficient k
      (SymmetricAlgebra.ι k g x * SymmetricAlgebra.ι k g x) 2 (PowerSeries.X ⊗ₜ φ) = φ x ^ 2 := by
  simp [LieAlgebra.FormalLoopAlgebra.invariantCoefficient,
    LieAlgebra.FormalLoopAlgebra.polynomialSeries, LieAlgebra.FormalLoopAlgebra.dualPairing]
  rw [← map_mul]
  change φ x * (φ x * (HahnSeries.ofPowerSeries ℤ k
    (PowerSeries.X * PowerSeries.X)).coeff ((2 : ℕ) : ℤ)) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff, ← pow_two, PowerSeries.coeff_X_pow_self]
  ring

/-- Degenerate: at `η = 0` a positive-degree `P` (here `P = ι 1`) has every coefficient `0`.
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
theorem invariantCoefficient_eta_zero (n : ℕ) :
    LieAlgebra.FormalLoopAlgebra.invariantCoefficient ℚ (SymmetricAlgebra.ι ℚ ℚ 1) n 0 = 0 := by
  simp [LieAlgebra.FormalLoopAlgebra.invariantCoefficient,
    LieAlgebra.FormalLoopAlgebra.polynomialSeries, LieAlgebra.FormalLoopAlgebra.dualPairing]

/-- `L^2 t^2 / 2! = 1` for `L = d/dt` on `ℚ[t]` (`u_{j2}` from `u_j = t^2`).
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
theorem dividedPower_derivative :
    Module.End.dividedPower (Polynomial.derivative : Module.End ℚ (Polynomial ℚ))
      (Polynomial.X ^ 2) 2 = 1 := by
  simp [Module.End.dividedPower, pow_two, Module.End.mul_apply]
  rw [← add_smul]
  norm_num

/-- Degenerate: `L^0 u / 0! = u`.
Catalogue: rt-con-generators-p-j-v-jk-z-cl-g-lifts-u-j-u-jk-z-g. -/
theorem dividedPower_zero (L : Module.End ℚ (Polynomial ℚ)) (u : Polynomial ℚ) :
    Module.End.dividedPower L u 0 = u := by
  simp [Module.End.dividedPower]

section AtiyahPlane

open MvPolynomial

/-- `ℚ[x, y]`. -/
abbrev Plane : Type := MvPolynomial (Fin 2) ℚ

/-- Degenerate torsor: the trivial group (`H = ℚ`) acting on `Spec P` over `X = Spec P`.
Catalogue: rt-con-atiyah-algebroid. -/
def trivialTorsor : AlgebraicGeometry.AffineTorsor ℚ Plane Plane ℚ where
  coaction := (Algebra.TensorProduct.rid ℚ Plane Plane).symm.toAlgHom
  coaction_counit := by ext; simp
  coaction_coassoc := by ext; simp
  bijective := by
    have : (Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
        (Algebra.TensorProduct.rid ℚ Plane Plane).symm.toAlgHom fun _ _ ↦ Commute.all _ _ :
          Plane ⊗[Plane] Plane →ₐ[Plane] Plane ⊗[ℚ] ℚ) =
        (Algebra.TensorProduct.rid ℚ Plane Plane).symm.toAlgHom.comp
          (Algebra.TensorProduct.lid Plane Plane).toAlgHom :=
      Algebra.TensorProduct.ext' fun a b => by simp
    rw [this]
    exact (Algebra.TensorProduct.rid ℚ Plane Plane).symm.bijective.comp
      (Algebra.TensorProduct.lid Plane Plane).bijective
  faithfullyFlat := inferInstance

/-- Degenerate: for the trivial group over `X = Spec P` every derivation is in `E_F`
(`E_F = Θ_X`).
Catalogue: rt-con-atiyah-algebroid. -/
theorem mem_atiyahAlgebroid_trivial (D : Derivation ℚ Plane Plane) :
    D ∈ Derivation.atiyahAlgebroid trivialTorsor :=
  ⟨fun r => ⟨D r, rfl⟩, fun p => by simp [trivialTorsor]⟩

/-- The anchor of `∂ₓ` sends `x` to `1`.
Catalogue: rt-con-atiyah-algebroid. -/
theorem atiyahAnchor_pderiv :
    Derivation.atiyahAnchor trivialTorsor ⟨pderiv 0, mem_atiyahAlgebroid_trivial _⟩ (X 0) = 1 := by
  have h := ((⟨pderiv 0, mem_atiyahAlgebroid_trivial _⟩ :
    Derivation.atiyahAlgebroid trivialTorsor).2.1 (X 0)).choose_spec
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact h.trans (by simp)

end AtiyahPlane

section AtiyahGm

open AddMonoidAlgebra

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

/-- `ℚ[ℤ] = ℚ[T, T⁻¹]`, the coordinate ring of `𝔾_m` (`single n 1 = Tⁿ`). -/
abbrev Gm : Type := AddMonoidAlgebra ℚ ℤ

/-- The inverse `T^m ⊗ T^n ↦ T^{m-n} ⊗ T^n` of the Galois map of the trivial
`𝔾_m`-torsor. -/
def gmGaloisInv : Gm ⊗[ℚ] Gm →ₐ[ℚ] Gm ⊗[ℚ] Gm :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (AddMonoidAlgebra.lift ℚ (Gm ⊗[ℚ] Gm) ℤ
      { toFun n := single (-n.toAdd) (1 : ℚ) ⊗ₜ single n.toAdd (1 : ℚ)
        map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
        map_mul' m n := by
          simp only [toAdd_mul, neg_add, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single,
            mul_one] })
    fun _ _ ↦ Commute.all _ _

/-- Degenerate torsor: the trivial `𝔾_m`-torsor `Spec ℚ[T, T⁻¹] → pt` over a point (`Θ_X = 0`),
coaction the comultiplication.
Catalogue: rt-con-atiyah-algebroid. -/
def gmTorsor : AlgebraicGeometry.AffineTorsor ℚ ℚ Gm Gm where
  coaction := Bialgebra.comulAlgHom ℚ Gm
  coaction_counit := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp
  coaction_coassoc := Coalgebra.coassoc
  bijective := by
    refine Function.bijective_iff_has_inverse.2 ⟨gmGaloisInv, fun x => ?_, fun x => ?_⟩
    · revert x
      refine DFunLike.congr_fun (f := gmGaloisInv.comp (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft (Bialgebra.comulAlgHom ℚ Gm) fun _ _ ↦ Commute.all _ _))
        (g := AlgHom.id ℚ _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [gmGaloisInv, Algebra.TensorProduct.one_def, ← one_def]
    · revert x
      refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft (Bialgebra.comulAlgHom ℚ Gm) fun _ _ ↦
          Commute.all _ _).comp gmGaloisInv) (g := AlgHom.id ℚ _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [gmGaloisInv, Algebra.TensorProduct.one_def, ← one_def]
  faithfullyFlat := inferInstance

/-- The linear map `Tⁿ ↦ n Tⁿ`. -/
def eulerLinear : Gm →ₗ[ℚ] Gm :=
  (Finsupp.lsum ℚ fun n : ℤ => (n : ℚ) • lsingle (R := ℚ) (S := ℚ) n) ∘ₗ
    (coeffLinearEquiv ℚ).toLinearMap

theorem eulerLinear_single (n : ℤ) (r : ℚ) :
    eulerLinear (single n r) = (n : ℚ) • single n r := by
  simp [eulerLinear, coeffLinearEquiv, coeff_single, lsingle_apply]

/-- The Euler field `T d/dT`, the invariant vector field of `𝔾_m`. -/
def eulerDerivation : Derivation ℚ Gm Gm :=
  Derivation.mk' eulerLinear fun a b => by
    induction a using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_smul, smul_add]; abel
    | single m r =>
      induction b using induction_linear with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_smul, smul_add]; abel
      | single n s =>
        rw [single_mul_single, eulerLinear_single, eulerLinear_single, eulerLinear_single,
          smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, single_mul_single,
          single_mul_single, add_comm n m, mul_comm s r, Int.cast_add]
        module

/-- The invariant Euler field is in `E_F` and, `F` lying over a point, its anchor is `0`
(it is vertical, in `𝔤_F`).
Catalogue: rt-con-atiyah-algebroid. -/
theorem atiyahAnchor_euler :
    ∃ h : eulerDerivation ∈ Derivation.atiyahAlgebroid gmTorsor,
      Derivation.atiyahAnchor gmTorsor ⟨eulerDerivation, h⟩ = 0 := by
  refine ⟨⟨fun r => ⟨0, by rw [map_zero, Derivation.map_algebraMap]⟩, fun p => ?_⟩, ?_⟩
  · induction p using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n r =>
      change Coalgebra.comul (eulerLinear (single n r)) =
        (eulerLinear.rTensor Gm) (Coalgebra.comul (single n r))
      simp [eulerLinear_single]
      rw [show single n ((n : ℚ) * r) = (n : ℚ) • single n r by rw [smul_single, smul_eq_mul],
        show single n (n : ℚ) = (n : ℚ) • single n (1 : ℚ) by
          rw [smul_single, smul_eq_mul, mul_one],
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · ext r
    simpa using (Derivation.atiyahAnchor gmTorsor ⟨eulerDerivation, _⟩).map_algebraMap r

/-- Non-instance: `T · T d/dT` is not `𝔾_m`-invariant, so it is not in `E_F`.
Catalogue: rt-con-atiyah-algebroid. -/
theorem not_mem_atiyahAlgebroid_gm :
    (single 1 1 : Gm) • eulerDerivation ∉ Derivation.atiyahAlgebroid gmTorsor := by
  intro h
  have h2 := h.2 (single 1 1)
  rw [Derivation.smul_apply, Derivation.coe_smul_linearMap] at h2
  have := congrArg (fun x => (LinearMap.mul' ℚ Gm x).coeff 3) h2
  simp [eulerDerivation, eulerLinear_single, single_mul_single, coeff_single,
    Finsupp.single_apply, gmTorsor] at this

/-- `ℚ[x][T, T⁻¹] ≅ ℚ[x] ⊗ ℚ[T, T⁻¹]`, the functions on `𝔸¹ × 𝔾_m` over `ℚ`. -/
abbrev LineGm : Type := AddMonoidAlgebra (Polynomial ℚ) ℤ

/-- The coaction `f(x) Tⁿ ↦ f(x) Tⁿ ⊗ Tⁿ` (`id ⊗ comul`), an `ℚ[x]`-algebra map. -/
def lineGmCoaction : LineGm →ₐ[Polynomial ℚ] LineGm ⊗[ℚ] Gm :=
  AddMonoidAlgebra.lift (Polynomial ℚ) (LineGm ⊗[ℚ] Gm) ℤ
    { toFun n := single n.toAdd 1 ⊗ₜ single n.toAdd (1 : ℚ)
      map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
      map_mul' m n := by
        simp only [toAdd_mul, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single, mul_one] }

theorem lineGmCoaction_single (n : ℤ) (r : Polynomial ℚ) :
    lineGmCoaction (single n r) = single n r ⊗ₜ single n (1 : ℚ) := by
  rw [lineGmCoaction, lift_single]
  simp [TensorProduct.smul_tmul', smul_single]

/-- The inverse `f(x) T^m ⊗ Tⁿ ↦ f(x) T^{m-n} ⊗ Tⁿ` of the Galois map of the trivial
`𝔾_m`-torsor over `𝔸¹`. -/
def lineGmGaloisInv : LineGm ⊗[ℚ] Gm →ₐ[Polynomial ℚ] LineGm ⊗[Polynomial ℚ] LineGm :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (AddMonoidAlgebra.lift ℚ (LineGm ⊗[Polynomial ℚ] LineGm) ℤ
      { toFun n := single (-n.toAdd) (1 : Polynomial ℚ) ⊗ₜ single n.toAdd (1 : Polynomial ℚ)
        map_one' := by simp [← one_def, Algebra.TensorProduct.one_def]
        map_mul' m n := by
          simp only [toAdd_mul, neg_add, Algebra.TensorProduct.tmul_mul_tmul, single_mul_single,
            mul_one] })
    fun _ _ ↦ Commute.all (S := LineGm ⊗[Polynomial ℚ] LineGm) _ _

/-- Inhabitant: the trivial `𝔾_m`-torsor `𝔸¹ × 𝔾_m → 𝔸¹` over `ℚ`: `R = ℚ[x]`,
`P = ℚ[x][T, T⁻¹] ≅ ℚ[x] ⊗ ℚ[T, T⁻¹]`, `H = ℚ[T, T⁻¹]`, coaction `id ⊗ comul`; a
positive-dimensional base and a nontrivial group (`atiyahAnchor_lineDx`,
`atiyahAnchor_lineEuler`).
Catalogue: rt-con-atiyah-algebroid. -/
def lineGmTorsor : AlgebraicGeometry.AffineTorsor ℚ (Polynomial ℚ) LineGm Gm where
  coaction := lineGmCoaction
  coaction_counit := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp [lineGmCoaction_single]
  coaction_coassoc := by
    refine LinearMap.ext fun x => ?_
    induction x using induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single n r => simp [lineGmCoaction_single]
  bijective := by
    refine Function.bijective_iff_has_inverse.2 ⟨lineGmGaloisInv, fun x => ?_, fun x => ?_⟩
    · revert x
      refine DFunLike.congr_fun (f := lineGmGaloisInv.comp (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft lineGmCoaction fun _ _ ↦
          Commute.all (S := LineGm ⊗[ℚ] Gm) _ _)) (g := AlgHom.id (Polynomial ℚ) _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [lineGmGaloisInv, lineGmCoaction_single, Algebra.TensorProduct.one_def, ← one_def]
    · revert x
      refine DFunLike.congr_fun (f := (Algebra.TensorProduct.lift
        Algebra.TensorProduct.includeLeft lineGmCoaction fun _ _ ↦
          Commute.all (S := LineGm ⊗[ℚ] Gm) _ _).comp lineGmGaloisInv)
        (g := AlgHom.id (Polynomial ℚ) _) ?_
      refine Algebra.TensorProduct.ext (algHom_ext (fun n => ?_) (Subsingleton.elim _ _))
        (algHom_ext (fun n => ?_) (Subsingleton.elim _ _)) <;>
        simp [lineGmGaloisInv, lineGmCoaction_single, Algebra.TensorProduct.one_def, ← one_def]
  faithfullyFlat := inferInstance

/-- The linear map `f(x) Tⁿ ↦ f'(x) Tⁿ`. -/
def lineDxLinear : LineGm →ₗ[ℚ] LineGm :=
  (Finsupp.lsum ℚ fun n : ℤ =>
    lsingle (R := ℚ) (S := Polynomial ℚ) n ∘ₗ Polynomial.derivative) ∘ₗ
      (coeffLinearEquiv ℚ).toLinearMap

theorem lineDxLinear_single (n : ℤ) (r : Polynomial ℚ) :
    lineDxLinear (single n r) = single n (Polynomial.derivative r) := by
  simp [lineDxLinear, coeffLinearEquiv, coeff_single, lsingle_apply]

/-- The horizontal field `∂ₓ ⊗ 1` on `𝔸¹ × 𝔾_m`. -/
def lineDx : Derivation ℚ LineGm LineGm :=
  Derivation.mk' lineDxLinear fun a b => by
    induction a using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_smul, smul_add]; abel
    | single m r =>
      induction b using induction_linear with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_smul, smul_add]; abel
      | single n s =>
        rw [single_mul_single, lineDxLinear_single, lineDxLinear_single, lineDxLinear_single,
          smul_eq_mul, smul_eq_mul, single_mul_single, single_mul_single, add_comm n m,
          ← single_add, Polynomial.derivative_mul, mul_comm s,
          add_comm (Polynomial.derivative r * s)]

/-- The linear map `f(x) Tⁿ ↦ n f(x) Tⁿ`. -/
def lineEulerLinear : LineGm →ₗ[ℚ] LineGm :=
  (Finsupp.lsum ℚ fun n : ℤ => (n : ℚ) • lsingle (R := ℚ) (S := Polynomial ℚ) n) ∘ₗ
    (coeffLinearEquiv ℚ).toLinearMap

theorem lineEulerLinear_single (n : ℤ) (r : Polynomial ℚ) :
    lineEulerLinear (single n r) = single n ((n : ℚ) • r) := by
  simp [lineEulerLinear, coeffLinearEquiv, coeff_single, lsingle_apply]

/-- The vertical Euler field `1 ⊗ T d/dT` on `𝔸¹ × 𝔾_m`. -/
def lineEuler : Derivation ℚ LineGm LineGm :=
  Derivation.mk' lineEulerLinear fun a b => by
    induction a using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_smul, smul_add]; abel
    | single m r =>
      induction b using induction_linear with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq, add_smul, smul_add]; abel
      | single n s =>
        rw [single_mul_single, lineEulerLinear_single, lineEulerLinear_single,
          lineEulerLinear_single, smul_eq_mul, smul_eq_mul, single_mul_single, single_mul_single,
          add_comm n m, ← single_add, Int.cast_add, mul_smul_comm, mul_smul_comm, mul_comm s r,
          add_smul, add_comm ((m : ℚ) • (r * s))]

/-- `∂ₓ ⊗ 1` preserves `ℚ[x]` and commutes with the coaction, so it is in `E_F`.
Catalogue: rt-con-atiyah-algebroid. -/
theorem lineDx_mem : lineDx ∈ Derivation.atiyahAlgebroid lineGmTorsor := by
  refine ⟨fun r => ⟨Polynomial.derivative r, ?_⟩, fun p => ?_⟩
  · change single 0 _ = lineDxLinear (single 0 r)
    rw [lineDxLinear_single]
    rfl
  · induction p using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n r =>
      change lineGmCoaction (lineDxLinear (single n r)) =
        (lineDxLinear.rTensor Gm) (lineGmCoaction (single n r))
      rw [lineDxLinear_single, lineGmCoaction_single, lineGmCoaction_single,
        LinearMap.rTensor_tmul, lineDxLinear_single]

/-- The anchor of `∂ₓ ⊗ 1 ∈ E_F` is `∂ₓ = d/dx` on `ℚ[x]`, and it is nonzero.
Catalogue: rt-con-atiyah-algebroid. -/
theorem atiyahAnchor_lineDx :
    Derivation.atiyahAnchor lineGmTorsor ⟨lineDx, lineDx_mem⟩ = Polynomial.derivative' ∧
      Derivation.atiyahAnchor lineGmTorsor ⟨lineDx, lineDx_mem⟩ ≠ 0 := by
  have key : ∀ r, Derivation.atiyahAnchor lineGmTorsor ⟨lineDx, lineDx_mem⟩ r =
      Polynomial.derivative r := fun r => by
    have h := ((⟨lineDx, lineDx_mem⟩ :
      Derivation.atiyahAlgebroid lineGmTorsor).2.1 r).choose_spec
    refine FaithfulSMul.algebraMap_injective (Polynomial ℚ) LineGm (h.trans ?_)
    change lineDxLinear (single 0 r) = single 0 _
    rw [lineDxLinear_single]
    rfl
  refine ⟨Derivation.ext fun r => (key r).trans rfl, fun h => ?_⟩
  have := key Polynomial.X
  rw [h, Derivation.zero_apply, Polynomial.derivative_X] at this
  exact zero_ne_one this

/-- The vertical Euler field `1 ⊗ T d/dT` commutes with the coaction and kills `ℚ[x]`,
so it is in `E_F`.
Catalogue: rt-con-atiyah-algebroid. -/
theorem lineEuler_mem : lineEuler ∈ Derivation.atiyahAlgebroid lineGmTorsor := by
  refine ⟨fun r => ⟨0, ?_⟩, fun p => ?_⟩
  · change single 0 0 = lineEulerLinear (single 0 r)
    rw [lineEulerLinear_single, Int.cast_zero, zero_smul]
  · induction p using induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n r =>
      change lineGmCoaction (lineEulerLinear (single n r)) =
        (lineEulerLinear.rTensor Gm) (lineGmCoaction (single n r))
      rw [lineEulerLinear_single, lineGmCoaction_single, lineGmCoaction_single,
        LinearMap.rTensor_tmul, lineEulerLinear_single]

/-- The anchor of `1 ⊗ T d/dT ∈ E_F` is `0` (it lies in `𝔤_F`), while the field itself
is nonzero (`T ↦ T`).
Catalogue: rt-con-atiyah-algebroid. -/
theorem atiyahAnchor_lineEuler :
    Derivation.atiyahAnchor lineGmTorsor ⟨lineEuler, lineEuler_mem⟩ = 0 ∧ lineEuler ≠ 0 := by
  refine ⟨Derivation.ext fun r => ?_, fun h => ?_⟩
  · have h := ((⟨lineEuler, lineEuler_mem⟩ :
      Derivation.atiyahAlgebroid lineGmTorsor).2.1 r).choose_spec
    refine FaithfulSMul.algebraMap_injective (Polynomial ℚ) LineGm (h.trans ?_)
    change lineEulerLinear (single 0 r) = single 0 0
    rw [lineEulerLinear_single, Int.cast_zero, zero_smul]
  · have := congrArg (fun D : Derivation ℚ LineGm LineGm => D (single 1 1)) h
    change lineEulerLinear (single 1 1) = 0 at this
    rw [lineEulerLinear_single, Int.cast_one, one_smul, single_eq_zero] at this
    exact one_ne_zero this

end AtiyahGm

namespace AlgebraicGeometry.OperTangentDatum

/-- `n = 0`, `b ⊗ ω = ℚ`, `∇ = id` on `ℚ`. -/
def datumId : OperTangentDatum ℚ ℚ ℚ := ⟨⊥, ⊤, LinearMap.id, le_top⟩
/-- `n = 0`, `b ⊗ ω = ℚ`, `∇ = 0` (all sections flat). -/
def datumZero : OperTangentDatum ℚ ℚ ℚ := ⟨⊥, ⊤, 0, le_top⟩
/-- `n = ℚ`, `b ⊗ ω = ℚ`, `∇ = id`. -/
def datumTop : OperTangentDatum ℚ ℚ ℚ := ⟨⊤, ⊤, LinearMap.id, le_top⟩

/-- Degenerate: if `∇` maps `n` onto `b ⊗ ω`, the tangent space (121) vanishes.
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
theorem tangentSpace_top_trivial (x : datumTop.TangentSpace) : x = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_map.2 ⟨u, Submodule.mem_top, rfl⟩

/-- Non-instance: with `n = 0` and `∇ = id`, `[1] ≠ 0` in `T_F` (only `∇(n)` is divided out).
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
theorem tangentSpace_id_ne_zero :
    (Submodule.Quotient.mk ⟨1, Submodule.mem_top⟩ : datumId.TangentSpace) ≠ 0 := by
  intro h
  have := (Submodule.Quotient.mk_eq_zero _).1 h
  obtain ⟨y, hy, hy1⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 this)
  rw [(Submodule.mem_bot ℚ).1 hy, map_zero] at hy1
  exact one_ne_zero hy1.symm

/-- With `n = 0` and `∇ = 0`, `[1] ≠ 0` in `T_F^⊥`.
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
theorem conormalSpace_zero_ne_zero :
    (Submodule.Quotient.mk ⟨1, by simp [datumZero]⟩ : datumZero.ConormalSpace) ≠ 0 := by
  intro h
  exact one_ne_zero ((Submodule.mem_bot ℚ).1
    (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h)))

/-- For `∇ = id`, `n = 0`, the operator (125) sends `[1]` to `[∇ 1] = [1] ≠ 0`.
Catalogue: rt-con-explicit-anchor-map-i-i-2-tangent-space-incarnation. -/
theorem conormalToTangent_id :
    datumId.conormalToTangent (Submodule.Quotient.mk ⟨1, by simp [datumId]⟩) =
      Submodule.Quotient.mk ⟨1, Submodule.mem_top⟩ ∧
    (Submodule.Quotient.mk ⟨1, Submodule.mem_top⟩ : datumId.TangentSpace) ≠ 0 :=
  ⟨rfl, tangentSpace_id_ne_zero⟩

/-- Degenerate: if `∇ = 0` every class of `T_F^⊥` is in `a_F`.
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
theorem kernelAlgebra_zero : datumZero.kernelAlgebra = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ x
  exact LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_map.2 ⟨0, Submodule.zero_mem _, rfl⟩))

/-- Non-instance: for `∇ = id`, `n = 0` the class `[1]` is not flat, so `[1] ∉ a_F`.
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
theorem not_mem_kernelAlgebra_id :
    (Submodule.Quotient.mk ⟨1, by simp [datumId]⟩ : datumId.ConormalSpace) ∉
      datumId.kernelAlgebra := by
  intro h
  have := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 h)
  obtain ⟨y, hy, hy1⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 this)
  rw [(Submodule.mem_bot ℚ).1 hy, map_zero] at hy1
  exact one_ne_zero hy1.symm

/-- Degenerate: if `n = 𝔤_F^O` the conormal space (122) is zero.
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
theorem conormalSpace_top_subsingleton : Subsingleton datumTop.ConormalSpace := by
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with | _ u => ?_
  induction y using Submodule.Quotient.induction_on with | _ v => ?_
  exact (Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 Submodule.mem_top)

/-- Degenerate: for `∇ = 0` the operator (125) is zero.
Catalogue: rt-con-explicit-anchor-map-i-i-2-tangent-space-incarnation. -/
theorem conormalToTangent_zero : datumZero.conormalToTangent = 0 := by
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with | _ u => ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map.2 ⟨0, Submodule.zero_mem _, rfl⟩)

/-- `G = GΩ = ℚ²`, `n = ℚe₁`, `∇ = id`, `b ⊗ ω = ℚ²`. -/
def datumPlane : OperTangentDatum ℚ (ℚ × ℚ) (ℚ × ℚ) :=
  ⟨LinearMap.range (LinearMap.inl ℚ ℚ ℚ), ⊤, LinearMap.id, le_top⟩

/-- With `n = ℚe₁ ≠ 0` and `∇ = id`, (125) sends `[e₁] = 0` to `0` and `[e₂]` to
`[e₂] ≠ 0`.
Catalogue: rt-con-explicit-anchor-map-i-i-2-tangent-space-incarnation. -/
theorem conormalToTangent_plane :
    datumPlane.conormalToTangent (Submodule.Quotient.mk ⟨(1, 0), by simp [datumPlane]⟩) = 0 ∧
      datumPlane.conormalToTangent (Submodule.Quotient.mk ⟨(0, 1), by simp [datumPlane]⟩) ≠
        0 := by
  refine ⟨(Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_map.2 ⟨(1, 0), LinearMap.mem_range.2 ⟨1, rfl⟩, by
      simp only [datumPlane, LinearMap.id_apply]; rfl⟩), fun h => ?_⟩
  change Submodule.Quotient.mk (datumPlane.nabla.restrict (fun _ hu => hu) _) = 0 at h
  obtain ⟨u, ⟨c, rfl⟩, hu⟩ :=
    Submodule.mem_map.1 (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h))
  exact zero_ne_one (congrArg Prod.snd hu : (0 : ℚ) = 1)

/-- `𝔤 = ℚ`, `𝔤_F^O = ℚ[[t]] ⊗ ℚ`, `n = 0`, `∇ = 0`. -/
def datumSeries : OperTangentDatum ℚ (PowerSeries ℚ ⊗[ℚ] ℚ) ℚ := ⟨⊥, ⊤, 0, le_top⟩

/-- Degenerate: `ψ[(2 + t) ⊗ 1] = 2`, the value at `t = 0` (`n = 0`, `∇ = 0`).
Catalogue: rt-con-maps-phi-psi-fiber-i-i-2-fiber-g-univ-n-univ. -/
theorem evalAtOrigin_series :
    datumSeries.evalAtOrigin
        (Submodule.Quotient.mk ⟨(2 + PowerSeries.X) ⊗ₜ 1, by simp [datumSeries]⟩) =
      Submodule.Quotient.mk 2 := by
  show Submodule.Quotient.mk (TensorProduct.lid ℚ ℚ ((PowerSeries.coeff 0).rTensor ℚ
    ((2 + PowerSeries.X : PowerSeries ℚ) ⊗ₜ[ℚ] (1 : ℚ)))) = _
  congr 1
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact map_ofNat _ 2

/-- `𝔤 = ℚ²` with `n_F^O = ℚ[[t]] ⊗ ℚe₁ ≠ 0` (so `n₀ = ℚe₁`), `∇ = 0` into
`b ⊗ ω = ℚ` (degenerate connection; used for `evalAtOrigin_split`).
Catalogue: rt-con-tangent-space-op-g-conormal-description-i-i. -/
def datumSplit : OperTangentDatum ℚ (PowerSeries ℚ ⊗[ℚ] (ℚ × ℚ)) ℚ :=
  ⟨LinearMap.range ((LinearMap.inl ℚ ℚ ℚ).lTensor (PowerSeries ℚ)), ⊤, 0, le_top⟩

/-- For `n₀ = ℚe₁`, `ψ[1 ⊗ e₁] = 0` while `ψ[1 ⊗ e₂] = [e₂] ≠ 0` in `𝔤/n₀`.
Catalogue: rt-con-maps-phi-psi-fiber-i-i-2-fiber-g-univ-n-univ. -/
theorem evalAtOrigin_split :
    datumSplit.evalAtOrigin (Submodule.Quotient.mk ⟨1 ⊗ₜ (1, 0), by simp [datumSplit]⟩) = 0 ∧
      datumSplit.evalAtOrigin (Submodule.Quotient.mk ⟨1 ⊗ₜ (0, 1), by simp [datumSplit]⟩) ≠
        0 := by
  unfold OperTangentDatum.evalAtOrigin
  simp only [Submodule.mapQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  refine ⟨Submodule.mem_map.2 ⟨1 ⊗ₜ (1, 0), LinearMap.mem_range.2 ⟨1 ⊗ₜ 1, rfl⟩, by simp⟩,
    fun h => ?_⟩
  obtain ⟨u, ⟨w, rfl⟩, hw⟩ := Submodule.mem_map.1 h
  have key : ∀ w : PowerSeries ℚ ⊗[ℚ] ℚ, ((TensorProduct.lid ℚ (ℚ × ℚ))
      ((PowerSeries.coeff 0).rTensor (ℚ × ℚ)
        ((LinearMap.inl ℚ ℚ ℚ).lTensor (PowerSeries ℚ) w))).2 = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp
    | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy, add_zero]
  have := key w
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe] at hw
  rw [hw] at this
  simp at this

end AlgebraicGeometry.OperTangentDatum

section OperLie

open AlgebraicGeometry

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `∇ = 0` on the abelian Lie algebra `ℚ`, `n = 0`. -/
def lieDatumZero : OperLieDatum ℚ ℚ ℚ :=
  ⟨⟨⊥, ⊤, 0, le_top⟩, fun u v => by simp [Ring.lie_def, mul_comm]⟩
/-- `∇ = id` on the abelian Lie algebra `ℚ`, `n = 0`. -/
def lieDatumId : OperLieDatum ℚ ℚ ℚ :=
  ⟨⟨⊥, ⊤, LinearMap.id, le_top⟩, fun u v => by simp [Ring.lie_def, mul_comm]⟩
/-- `∇ = 0`, `n = ℚ` (so `n ∩ ker ∇ ≠ 0`). -/
def lieDatumTopZero : OperLieDatum ℚ ℚ ℚ :=
  ⟨⟨⊤, ⊤, 0, le_top⟩, fun u v => by simp [Ring.lie_def, mul_comm]⟩

/-- Degenerate: for `∇ = 0` every section is flat, `a_F = 𝔤_F^O`.
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
theorem flatAlgebra_zero : lieDatumZero.flatAlgebra = ⊤ :=
  eq_top_iff.2 fun u _ => show lieDatumZero.nabla u = 0 from rfl

/-- Non-instance: for `∇ = id`, `1` is not flat.
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
theorem not_mem_flatAlgebra_id : (1 : ℚ) ∉ lieDatumId.flatAlgebra := fun h =>
  one_ne_zero (show lieDatumId.nabla 1 = 0 from h)

/-- Characterisation (126): the flat sections map onto the kernel of (124)/(125), injectively when
`n_F^O ∩ ker ∇ = 0`, so then `a_F = {u | ∇u = 0}` is that kernel.
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
theorem flatToConormal_kernel {k G GΩ : Type*} [CommRing k] [LieRing G] [LieAlgebra k G]
    [AddCommGroup GΩ] [Module k GΩ] [LieRingModule G GΩ] (D : OperLieDatum k G GΩ) :
    LinearMap.range D.flatToConormal = D.kernelAlgebra ∧
      (D.n ⊓ LinearMap.ker D.nabla = ⊥ → Function.Injective D.flatToConormal) := by
  refine ⟨le_antisymm ?_ ?_, fun h u v huv => ?_⟩
  · rintro _ ⟨u, rfl⟩
    refine LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    change D.nabla u ∈ D.n.map D.nabla
    rw [LinearMap.mem_ker.1 u.2]
    exact zero_mem _
  · intro x hx
    induction x using Submodule.Quotient.induction_on with | _ w => ?_
    have hx' := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hx)
    obtain ⟨m, hm, hmw⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hx')
    refine ⟨⟨(w : G) - m, ?_⟩, ?_⟩
    · show D.nabla ((w : G) - m) = 0
      rw [map_sub, hmw]
      exact sub_self _
    · change Submodule.Quotient.mk _ = Submodule.Quotient.mk w
      rw [Submodule.Quotient.eq]
      show ((w : G) - m) - w ∈ D.n
      rw [sub_sub_cancel_left]
      exact D.n.neg_mem hm
  · change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at huv
    rw [Submodule.Quotient.eq] at huv
    have hmem : (u : G) - v ∈ D.n ⊓ LinearMap.ker D.nabla :=
      Submodule.mem_inf.2 ⟨huv, by
        rw [LinearMap.mem_ker, map_sub, LinearMap.mem_ker.1 u.2, LinearMap.mem_ker.1 v.2,
          sub_zero]⟩
    rw [h, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem

/-- Non-instance: without `n ∩ ker ∇ = 0` (here `n = ℚ`, `∇ = 0`) the comparison (126) fails.
Catalogue: rt-def-lie-subalgebra-af-kernel-oper-tangent-space-operator. -/
theorem flatToConormal_topZero_not_injective :
    ¬ Function.Injective lieDatumTopZero.flatToConormal := by
  intro hinj
  have h1 : (1 : ℚ) ∈ lieDatumTopZero.flatAlgebra := show lieDatumTopZero.nabla 1 = 0 from rfl
  have := hinj (a₁ := ⟨1, h1⟩) (a₂ := 0)
    ((Submodule.Quotient.eq _).2 (Submodule.mem_comap.2 Submodule.mem_top))
  exact one_ne_zero (congrArg Subtype.val this)

end OperLie
