import Canon.Topology.Knot.Kontsevich.Integral
import Canon.Models.KontsevichCarriers.Contraction
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

noncomputable section

namespace KontsevichCarriers

section Even

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  (𝓛 : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition 𝓛]

/-- For a purely even `𝔤` whose super bracket is the Lie bracket, `S(𝔤)` is `ℂ[Xᵢ]` through the
basis `b`, and there the superadjoint action is `LieAlgebra.polynomialAdjoint b`. -/
def evenCaseStatement (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L) : Prop :=
  𝓛 1 = ⊥ → (∀ x y, g.bracket x y = ⁅x, y⁆) →
    ∃ e : SuperSymmetricAlgebra 𝓛 ≃ₐ[ℂ] MvPolynomial ι ℂ,
      (∀ i, e (superSymι 𝓛 (b i)) = MvPolynomial.X i) ∧
      ∀ (x : L) (D : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛),
        IsSuperAdjoint g 0 x D →
          e.toLinearMap ∘ₗ D = (LieAlgebra.polynomialAdjoint b x).toLinearMap ∘ₗ e.toLinearMap

end Even

section EvenMended

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  (𝓛 : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition 𝓛]

/-- For a purely even `𝔤` whose super bracket is the Lie bracket, the equivalence
`S(𝔤) ≃ ℂ[Xᵢ]` with `ι (b i) ↦ Xᵢ` carries the coinvariant relations and the invariants onto the
module's, and so induces an equivalence of the coinvariants with the module's. -/
def evenCoinvariantsStatement (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L) : Prop :=
  𝓛 1 = ⊥ → (∀ x y, g.bracket x y = ⁅x, y⁆) →
    ∃ e : SuperSymmetricAlgebra 𝓛 ≃ₐ[ℂ] MvPolynomial ι ℂ,
      (∀ i, e (superSymι 𝓛 (b i)) = MvPolynomial.X i) ∧
      (superCoinvariantRel g).map e.toLinearMap = LieAlgebra.polynomialCoinvariantRel b ∧
      (superInvariants g).map e.toLinearMap = LieAlgebra.polynomialInvariants b ∧
      ∃ φ : SuperCoinvariants g ≃ₗ[ℂ] LieAlgebra.PolynomialCoinvariants b,
        ∀ s, φ (Submodule.Quotient.mk s) = Submodule.Quotient.mk (e s)

/-- For a purely even `𝔤`, every pairing of `S(𝔤)` with `P 1 1 = 1`, `P 1 (y t) = 0` and
`P (s x) t = P s (∂_x t)` (the recursion of `superPairingRightStatement`) is
`LieAlgebra.symmetricPairing b B` read through `S(𝔤) ≃ ℂ[Xᵢ]`, first slot to first slot. -/
def evenPairingRightStatement (b : Module.Basis ι ℂ L) (B : LinearMap.BilinForm ℂ L) : Prop :=
  𝓛 1 = ⊥ → ∃ e : SuperSymmetricAlgebra 𝓛 ≃ₐ[ℂ] MvPolynomial ι ℂ,
    (∀ i, e (superSymι 𝓛 (b i)) = MvPolynomial.X i) ∧
    ∀ P : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] ℂ,
      P 1 1 = 1 → (∀ y t, P 1 (superSymι 𝓛 y * t) = 0) →
      (∀ (p : ZMod 2) (x : L), x ∈ 𝓛 p → ∀ D, IsContraction B p x D →
        ∀ s t, P (s * superSymι 𝓛 x) t = P s (D t)) →
      ∀ u v, P u v = LieAlgebra.symmetricPairing b B (e u) (e v)

end EvenMended

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

open LieSuperalgebra

variable {k L : Type*} [Field k] [AddCommGroup L] [Module k L] {𝓛 : ZMod 2 → Submodule k L}
  [DirectSum.Decomposition 𝓛]

/-- When the odd part is zero, every vector is even. -/
theorem mem_even_of_odd_eq_bot (h : 𝓛 1 = ⊥) (x : L) : x ∈ 𝓛 0 := by
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  induction x using DirectSum.Decomposition.inductionOn 𝓛 with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | homogeneous x =>
    rename_i i
    rcases h2 i with rfl | rfl
    · exact x.2
    · obtain ⟨x, hx⟩ := x
      rw [h, Submodule.mem_bot] at hx
      subst hx
      exact zero_mem _

/-- When the odd part is zero, the generators of `S(L)` commute. -/
theorem superSymι_mul_comm (h : 𝓛 1 = ⊥) (x y : L) :
    superSymι 𝓛 x * superSymι 𝓛 y = superSymι 𝓛 y * superSymι 𝓛 x := by
  have hrel := RingQuot.mkAlgHom_rel k
    (EnvelopingRel.lie_compat (g := zeroBracket 𝓛) 0 0 x y
      (mem_even_of_odd_eq_bot h x) (mem_even_of_odd_eq_bot h y))
  simp only [map_mul, map_add, ZMod.val_zero, mul_zero, pow_zero, one_smul] at hrel
  have hb : (zeroBracket 𝓛).bracket x y = 0 := rfl
  rw [hb, map_zero, map_zero, add_zero] at hrel
  exact hrel

/-- The algebra map `S(L) → Sym(L)`, `ι x ↦ ι x`, for `L₁ = 0`: the relations of `S(L)` hold in
`Sym(L)` because there every product of generators commutes and odd generators are zero. -/
def superSymToSymmetric (h : 𝓛 1 = ⊥) : SuperSymmetricAlgebra 𝓛 →ₐ[k] SymmetricAlgebra k L :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (SymmetricAlgebra.ι k L), by
    have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
    rintro _ _ ⟨i, j, x, y, hx, hy⟩
    rw [map_add, map_smul, map_mul, map_mul]
    simp only [TensorAlgebra.lift_ι_apply, zeroBracket, LinearMap.zero_apply, map_zero, add_zero]
    rcases h2 i with rfl | rfl
    · rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, mul_comm]
    · rw [h, Submodule.mem_bot] at hx
      rw [hx, map_zero, zero_mul, mul_zero, smul_zero]⟩

/-- The algebra map `Sym(L) → S(L)`, `ι x ↦ ι x`, for `L₁ = 0`: it is well defined because the
generators of `S(L)` commute. -/
def symmetricToSuperSym (h : 𝓛 1 = ⊥) : SymmetricAlgebra k L →ₐ[k] SuperSymmetricAlgebra 𝓛 :=
  RingCon.liftₐ (TensorAlgebra.symRingCon k L)
    (RingQuot.mkAlgHom k (zeroBracket 𝓛).EnvelopingRel) <| by
      refine RingCon.ringConGen_le.2 fun a b hab => ?_
      induction hab with
      | mul_comm x y =>
        rw [RingCon.ker_apply, map_mul, map_mul]
        exact superSymι_mul_comm h x y

/-- The first map sends the generator `ι x` of `S(L)` to the generator `ι x` of `Sym(L)`. -/
theorem superSymToSymmetric_ι (h : 𝓛 1 = ⊥) (x : L) :
    superSymToSymmetric h (superSymι 𝓛 x) = SymmetricAlgebra.ι k L x := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k x)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

/-- The second map sends the generator `ι x` of `Sym(L)` to the generator `ι x` of `S(L)`. -/
theorem symmetricToSuperSym_ι (h : 𝓛 1 = ⊥) (x : L) :
    symmetricToSuperSym h (SymmetricAlgebra.ι k L x) = superSymι 𝓛 x :=
  rfl

/-- For `L₁ = 0` the supersymmetric algebra is the symmetric algebra: `S(L) ≃ Sym(L)`, the two
maps `ι x ↦ ι x` written out. -/
def superSymEquivSymmetric (h : 𝓛 1 = ⊥) : SuperSymmetricAlgebra 𝓛 ≃ₐ[k] SymmetricAlgebra k L :=
  AlgEquiv.ofAlgHom (superSymToSymmetric h) (symmetricToSuperSym h)
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun x => by
      change superSymToSymmetric h (superSymι 𝓛 x) = _
      exact (superSymToSymmetric_ι h x).trans rfl))
    (RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun x => by
      change symmetricToSuperSym h (superSymToSymmetric h (superSymι 𝓛 x)) = superSymι 𝓛 x
      rw [superSymToSymmetric_ι, symmetricToSuperSym_ι])))

/-- The equivalence sends the generator `ι x` to the generator `ι x`. -/
theorem superSymEquivSymmetric_ι (h : 𝓛 1 = ⊥) (x : L) :
    superSymEquivSymmetric h (superSymι 𝓛 x) = SymmetricAlgebra.ι k L x :=
  superSymToSymmetric_ι h x

/-- For `L₁ = 0` and a basis `b` of `L`, `S(L)` is the polynomial algebra `k[Xᵢ]`: the equivalence
`S(L) ≃ Sym(L)` followed by `Sym(L) ≃ k[Xᵢ]`, `ι (b i) ↦ Xᵢ`. -/
def superSymEquivMvPolynomial {ι : Type*} (h : 𝓛 1 = ⊥) (b : Module.Basis ι k L) :
    SuperSymmetricAlgebra 𝓛 ≃ₐ[k] MvPolynomial ι k :=
  (superSymEquivSymmetric h).trans (SymmetricAlgebra.equivMvPolynomial b)

/-- The equivalence with the polynomial algebra sends `ι (b i)` to `Xᵢ`: the first half of the
even case. -/
theorem superSymEquivMvPolynomial_ι {ι : Type*} (h : 𝓛 1 = ⊥) (b : Module.Basis ι k L) (i : ι) :
    superSymEquivMvPolynomial h b (superSymι 𝓛 (b i)) = MvPolynomial.X i := by
  rw [superSymEquivMvPolynomial, AlgEquiv.trans_apply, superSymEquivSymmetric_ι,
    SymmetricAlgebra.equivMvPolynomial_ι_apply]

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  {𝓛 : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition 𝓛]

/-- The equivalence sends a generator `ι y` to the linear form of `y` in the variables. -/
theorem superSymEquivMvPolynomial_ι_eq_sum (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L) (y : L) :
    superSymEquivMvPolynomial h b (superSymι 𝓛 y) = ∑ j, b.repr y j • MvPolynomial.X j := by
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_smul, superSymEquivMvPolynomial_ι]

/-- On generators, the equivalence turns `ι [x, y]` into `polynomialAdjoint b x` of `ι y`. -/
theorem symmetricAdjoint_superSymEquiv_ι (h : 𝓛 1 = ⊥) (b : Module.Basis ι ℂ L) (x y : L) :
    LieAlgebra.polynomialAdjoint b x (superSymEquivMvPolynomial h b (superSymι 𝓛 y)) =
      superSymEquivMvPolynomial h b (superSymι 𝓛 ⁅x, y⁆) := by
  have key : (LieAlgebra.polynomialAdjoint b x).toLinearMap ∘ₗ
      (superSymEquivMvPolynomial h b).toLinearMap ∘ₗ superSymι 𝓛 =
      (superSymEquivMvPolynomial h b).toLinearMap ∘ₗ superSymι 𝓛 ∘ₗ
        LieModule.toEnd ℂ L L x := by
    refine b.ext fun i => ?_
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
      LieModule.toEnd_apply_apply, superSymEquivMvPolynomial_ι,
      superSymEquivMvPolynomial_ι_eq_sum]
    rw [LieAlgebra.polynomialAdjoint, MvPolynomial.mkDerivation_X]
  simpa using LinearMap.congr_fun key y

/-- The even case: for `𝔤₁ = 0` with the Lie bracket, every superadjoint action of parity `0`
is carried by `S(𝔤) ≃ ℂ[Xᵢ]` to `polynomialAdjoint b x`. -/
theorem superSymEquiv_comp_eq (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L)
    (h : 𝓛 1 = ⊥) (hbr : ∀ x y, g.bracket x y = ⁅x, y⁆) (x : L)
    (D : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛)
    (hD : IsSuperAdjoint g 0 x D) :
    (superSymEquivMvPolynomial h b).toLinearMap ∘ₗ D =
      (LieAlgebra.polynomialAdjoint b x).toLinearMap ∘ₗ
        (superSymEquivMvPolynomial h b).toLinearMap := by
  refine linearMap_eq ?_ fun q y hy s hs => ?_
  · simp [hD.1]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe] at hs ⊢
    rw [hD.2 q y hy s, map_mul, Derivation.leibniz, symmetricAdjoint_superSymEquiv_ι, ← hs,
      hbr, ZMod.val_zero, zero_mul, pow_zero, one_smul, map_add, map_mul, map_mul,
      smul_eq_mul, smul_eq_mul, add_comm, mul_comm (superSymEquivMvPolynomial h b s)]

/-- The header's even-case statement holds, with `e` the equivalence `S(𝔤) ≃ ℂ[Xᵢ]` built
directly from the two quotient maps and the basis. -/
theorem evenCaseStatement_holds (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L) :
    evenCaseStatement 𝓛 g b := fun h hbr =>
  ⟨superSymEquivMvPolynomial h b, superSymEquivMvPolynomial_ι h b,
    fun x D hD => superSymEquiv_comp_eq g b h hbr x D hD⟩

end SuperSymmetricAlgebra

end KontsevichCarriers

end

noncomputable section

namespace KontsevichCarriers

namespace SuperSymmetricAlgebra

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  {𝓛 : ZMod 2 → Submodule ℂ L} [DirectSum.Decomposition 𝓛]

/-- When the odd part is zero, a superadjoint action of any parity is one of parity `0`: an odd
`y` is zero, so the sign never acts. -/
theorem isSuperAdjoint_zero_of_odd_eq_bot (h : 𝓛 1 = ⊥) {g : LieSuperalgebra 𝓛} {p : ZMod 2}
    {x : L} {D : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperAdjoint g p x D) : IsSuperAdjoint g 0 x D := by
  refine ⟨hD.1, fun q y hy s => ?_⟩
  have h2 : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases h2 q with rfl | rfl
  · rw [hD.2 0 y hy s]
    simp
  · rw [h, Submodule.mem_bot] at hy
    subst hy
    simp

/-- Any superadjoint action, of any parity, is carried to `polynomialAdjoint b x`. -/
theorem superSymEquiv_apply_eq (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L)
    (h : 𝓛 1 = ⊥) (hbr : ∀ x y, g.bracket x y = ⁅x, y⁆) {p : ZMod 2} {x : L}
    {D : SuperSymmetricAlgebra 𝓛 →ₗ[ℂ] SuperSymmetricAlgebra 𝓛}
    (hD : IsSuperAdjoint g p x D) (s : SuperSymmetricAlgebra 𝓛) :
    superSymEquivMvPolynomial h b (D s) =
      LieAlgebra.polynomialAdjoint b x (superSymEquivMvPolynomial h b s) :=
  LinearMap.congr_fun
    (superSymEquiv_comp_eq g b h hbr x D (isSuperAdjoint_zero_of_odd_eq_bot h hD)) s

/-- The equivalence carries the coinvariant relations onto the module's. -/
theorem map_superCoinvariantRel (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L)
    (h : 𝓛 1 = ⊥) (hbr : ∀ x y, g.bracket x y = ⁅x, y⁆) :
    (superCoinvariantRel g).map (superSymEquivMvPolynomial h b).toLinearMap =
      LieAlgebra.polynomialCoinvariantRel b := by
  rw [superCoinvariantRel, Submodule.map_span, LieAlgebra.polynomialCoinvariantRel]
  congr 1
  ext u
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range, AlgEquiv.toLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨p, x, hx, D, hD, s, rfl⟩, rfl⟩
    exact ⟨x, superSymEquivMvPolynomial h b s, (superSymEquiv_apply_eq g b h hbr hD s).symm⟩
  · rintro ⟨x, t, rfl⟩
    have hx := mem_even_of_odd_eq_bot h x
    refine ⟨superAdjoint g hx ((superSymEquivMvPolynomial h b).symm t),
      ⟨0, x, hx, _, isSuperAdjoint_superAdjoint g hx, _, rfl⟩, ?_⟩
    rw [superSymEquiv_apply_eq g b h hbr (isSuperAdjoint_superAdjoint g hx),
      AlgEquiv.apply_symm_apply]

/-- The equivalence carries the invariants onto the module's. -/
theorem map_superInvariants (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L)
    (h : 𝓛 1 = ⊥) (hbr : ∀ x y, g.bracket x y = ⁅x, y⁆) :
    (superInvariants g).map (superSymEquivMvPolynomial h b).toLinearMap =
      LieAlgebra.polynomialInvariants b := by
  ext u
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, superInvariants,
    LieAlgebra.polynomialInvariants, Submodule.mem_iInf, LinearMap.mem_ker,
    Derivation.coeFn_coe]
  constructor
  · rintro ⟨s, hs, rfl⟩ x
    have hx := mem_even_of_odd_eq_bot h x
    rw [← superSymEquiv_apply_eq g b h hbr (isSuperAdjoint_superAdjoint g hx),
      hs 0 x hx _ (isSuperAdjoint_superAdjoint g hx), map_zero]
  · intro hu
    refine ⟨(superSymEquivMvPolynomial h b).symm u, fun p x hx D hD => ?_,
      AlgEquiv.apply_symm_apply _ _⟩
    apply (superSymEquivMvPolynomial h b).injective
    rw [superSymEquiv_apply_eq g b h hbr hD, AlgEquiv.apply_symm_apply, hu, map_zero]

/-- The induced equivalence of the coinvariants with the module's. -/
def superCoinvariantsEquiv (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L)
    (h : 𝓛 1 = ⊥) (hbr : ∀ x y, g.bracket x y = ⁅x, y⁆) :
    SuperCoinvariants g ≃ₗ[ℂ] LieAlgebra.PolynomialCoinvariants b :=
  Submodule.Quotient.equiv _ _ (superSymEquivMvPolynomial h b).toLinearEquiv
    (map_superCoinvariantRel g b h hbr)

/-- The induced equivalence sends the class of `s` to the class of `e s`. -/
theorem superCoinvariantsEquiv_mk (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L)
    (h : 𝓛 1 = ⊥) (hbr : ∀ x y, g.bracket x y = ⁅x, y⁆) (s : SuperSymmetricAlgebra 𝓛) :
    superCoinvariantsEquiv g b h hbr (Submodule.Quotient.mk s) =
      Submodule.Quotient.mk (superSymEquivMvPolynomial h b s) :=
  rfl

/-- The even-case statement of the coinvariants and invariants holds. -/
theorem evenCoinvariantsStatement_holds (g : LieSuperalgebra 𝓛) (b : Module.Basis ι ℂ L) :
    evenCoinvariantsStatement 𝓛 g b := fun h hbr =>
  ⟨superSymEquivMvPolynomial h b, superSymEquivMvPolynomial_ι h b,
    map_superCoinvariantRel g b h hbr, map_superInvariants g b h hbr,
    superCoinvariantsEquiv g b h hbr, superCoinvariantsEquiv_mk g b h hbr⟩

end SuperSymmetricAlgebra

end KontsevichCarriers

end

