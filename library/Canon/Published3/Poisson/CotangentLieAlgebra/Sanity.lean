import Canon.Lemmas.Poisson.PolynomialBracket
import Canon.Published3.Poisson.CotangentLieAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tests for the cotangent Lie algebra of a Poisson structure at a zero

* The bracket is `[df, dg] = d{f, g}`, and the differentials fill the cotangent space `𝔪/𝔪²`.
* A linear Poisson structure gives back its Lie algebra, and every Lie algebra with a basis has one.
* At the unit of a Poisson algebraic group the Poisson structure vanishes.
-/

namespace Published3.CotangentLieAlgebraSanity

open MvPolynomial TensorProduct

section General

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {P : PoissonAlgebra k A}
  {ε : A →ₐ[k] k} {h : ∀ f g, ε (P.bracket f g) = 0}

/-- **The bracket of two differentials** is the differential of the bracket. -/
theorem lie_mk (f g : RingHom.ker ε) :
    ⁅CotangentLieAlgebra.mk P ε h f, CotangentLieAlgebra.mk P ε h g⁆ =
      CotangentLieAlgebra.mk P ε h ⟨P.bracket f g, h f g⟩ :=
  rfl

/-- Every covector is a differential. -/
theorem mk_surjective : Function.Surjective (CotangentLieAlgebra.mk P ε h) :=
  Ideal.toCotangent_surjective _

/-- Two functions have the same differential exactly if they agree to second order. -/
theorem mk_eq_mk_iff (f g : RingHom.ker ε) :
    CotangentLieAlgebra.mk P ε h f = CotangentLieAlgebra.mk P ε h g ↔
      (f - g : A) ∈ RingHom.ker ε ^ 2 :=
  Ideal.toCotangent_eq _

end General

/-- **At the unit of a Poisson algebraic group** the Poisson structure vanishes. -/
theorem counit_bracket {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    (P : PoissonHopfAlgebra k H) (f g : H) : Bialgebra.counitAlgHom k H (P.bracket f g) = 0 := by
  let ε := Coalgebra.counit (R := k) (A := H)
  have key : ∀ X Y : H ⊗[k] H, TensorProduct.lid k k (TensorProduct.map ε ε (P.tensorBracket X Y)) =
      ε (P.bracket (TensorProduct.lid k H (ε.rTensor H X))
          (TensorProduct.lid k H (ε.rTensor H Y))) +
        ε (P.bracket (TensorProduct.rid k H (ε.lTensor H X))
          (TensorProduct.rid k H (ε.lTensor H Y))) := fun X Y => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']; ring
    | tmul a b =>
      induction Y using TensorProduct.induction_on with
      | zero => simp
      | add Y Y' hY hY' => simp only [map_add, hY, hY']; ring
      | tmul c d => simp [PoissonAlgebra.tensorBracket, ε]; ring
  have h1 := key (Coalgebra.comul f) (Coalgebra.comul g)
  rw [← P.comul_bracket] at h1
  have h2 : ∀ a : H, TensorProduct.lid k k (TensorProduct.map ε ε (Coalgebra.comul a)) = ε a :=
    fun a => by
      rw [← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
        LinearMap.lTensor_tmul, TensorProduct.lid_tmul, one_smul]
  rw [h2] at h1
  simpa [ε] using h1

/-- **Linear Poisson structures.** For a Lie algebra `L` with a basis the polynomials in the basis
elements have a Poisson structure that extends the bracket of `L`, the space of linear polynomials.
Its cotangent Lie algebra at the origin is `L`. -/
theorem exists_linear {k σ L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    (b : Module.Basis σ k L) :
    ∃ P : PoissonAlgebra k (MvPolynomial σ k),
      (∀ x y, P.bracket (b.constr k X x) (b.constr k X y) = b.constr k X ⁅x, y⁆) ∧
        ∃ h : ∀ f g, aeval (0 : σ → k) (P.bracket f g) = 0,
          Nonempty (L ≃ₗ⁅k⁆ CotangentLieAlgebra P (aeval 0) h) := by
  classical
  set lin : L →ₗ[k] MvPolynomial σ k := b.constr k X with hlin
  have hb : ∀ i, lin (b i) = X i := fun i => b.constr_basis k X i
  let c : σ → σ → MvPolynomial σ k := fun i j => lin ⁅b i, b j⁆
  have hc : ∀ i j, c i j = -c j i := fun i j => by
    simp only [c]
    rw [← lie_skew, map_neg]
  have hbr : ∀ x y, PoissonAlgebra.polyBracket c (lin x) (lin y) = lin ⁅x, y⁆ := by
    have e : (PoissonAlgebra.polyBracket c).compl₁₂ lin lin =
        (LieModule.toEnd k L L : L →ₗ[k] L →ₗ[k] L).compr₂ lin :=
      b.ext fun i => b.ext fun j => by
        simp [hb, PoissonAlgebra.polyBracket_X_X hc, c]
    exact fun x y => LinearMap.congr_fun₂ e x y
  obtain ⟨P, hP, -⟩ := PoissonAlgebra.exists_bracket_X_X c (fun i => by simp [c]) hc
    fun i j l => by
      simp only [c]
      rw [← hb i, ← hb j, ← hb l, hbr, hbr, hbr, leibniz_lie, map_add]
  have hbr' : ∀ x y, P.bracket (lin x) (lin y) = lin ⁅x, y⁆ := fun x y => by rw [hP, hbr]
  let ε : MvPolynomial σ k →ₐ[k] k := aeval 0
  have hεX : ∀ i, ε (X i) = 0 := fun i => aeval_X _ i
  have h0 : ∀ x, ε (lin x) = 0 := fun x => by
    have e : ε.toLinearMap ∘ₗ lin = 0 := b.ext fun i => by simp [hb, hεX]
    exact LinearMap.congr_fun e x
  have hX : ∀ i q, ε (P.bracket (X i) q) = 0 := fun i q => by
    rw [hP]
    induction q using MvPolynomial.induction_on with
    | C a => rw [PoissonAlgebra.polyBracket_C_right, map_zero]
    | add q q' hq hq' => rw [map_add, map_add, hq, hq', add_zero]
    | mul_X q j hq =>
      rw [PoissonAlgebra.polyBracket_mul_right, map_add, map_mul, map_mul, hq, mul_zero, add_zero,
        PoissonAlgebra.polyBracket_X_X hc, h0, mul_zero]
  have h : ∀ f g, ε (P.bracket f g) = 0 := fun f g => by
    rw [hP]
    induction f using MvPolynomial.induction_on with
    | C a => rw [PoissonAlgebra.polyBracket_C_left, map_zero]
    | add q q' hq hq' => rw [map_add, LinearMap.add_apply, map_add, hq, hq', add_zero]
    | mul_X q j hq =>
      rw [PoissonAlgebra.polyBracket_mul_left, map_add, map_mul, map_mul, hq, mul_zero, add_zero,
        ← hP, hX, mul_zero]
  let e₀ : L →ₗ[k] CotangentLieAlgebra P ε h := CotangentLieAlgebra.mk P _ h ∘ₗ
    lin.codRestrict ((RingHom.ker ε).restrictScalars k) h0
  have hinj : Function.Injective e₀ := (injective_iff_map_eq_zero e₀).2 fun x hx => by
    have h1 : lin x ∈ RingHom.ker ε ^ 2 := (Ideal.toCotangent_eq_zero _ _).1 hx
    have h2 : ∀ l, ∀ p ∈ RingHom.ker ε ^ 2,
        ε (pderiv l p) = 0 := fun l p hp => by
      rw [pow_two] at hp
      induction hp using Submodule.mul_induction_on' with
      | mem_mul_mem p hp q hq =>
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          (RingHom.mem_ker).1 hp, (RingHom.mem_ker).1 hq, zero_mul, zero_mul, add_zero]
      | add p _ q _ hp hq => rw [map_add, map_add, hp, hq, add_zero]
    have h3 : ∀ l, ε.toLinearMap ∘ₗ (pderiv l).toLinearMap ∘ₗ lin = b.coord l :=
      fun l => b.ext fun i => by
        rcases eq_or_ne i l with rfl | hi
        · simp [hb]
        · simp [hb, pderiv_X_of_ne hi, Finsupp.single_eq_of_ne hi.symm]
    exact b.ext_elem fun l => by
      rw [map_zero, Finsupp.zero_apply, ← h2 l _ h1]
      exact (LinearMap.congr_fun (h3 l) x).symm
  have hsurj : Function.Surjective e₀ := fun v => by
    obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ v
    have h1 : ∀ p : MvPolynomial σ k, ∃ x, lin x - (p - C (ε p)) ∈
        RingHom.ker ε ^ 2 := fun p => by
      induction p using MvPolynomial.induction_on with
      | C a => exact ⟨0, by simp⟩
      | add p q hp hq =>
        obtain ⟨x, hx⟩ := hp
        obtain ⟨y, hy⟩ := hq
        refine ⟨x + y, ?_⟩
        convert add_mem hx hy using 1
        simp only [map_add]
        ring
      | mul_X p i _ =>
        refine ⟨ε p • b i, ?_⟩
        have hp : C (ε p) - p ∈ RingHom.ker ε := by
          simp [RingHom.mem_ker]
        have hi : (X i : MvPolynomial σ k) ∈ RingHom.ker ε := by
          simp [RingHom.mem_ker, hεX]
        rw [pow_two]
        convert Ideal.mul_mem_mul hp hi using 1
        simp [hb, hεX, smul_eq_C_mul]
        ring
    obtain ⟨x, hx⟩ := h1 f
    refine ⟨x, (Ideal.toCotangent_eq _).2 ?_⟩
    rwa [(RingHom.mem_ker).1 f.2, C_0, sub_zero] at hx
  exact ⟨P, hbr', h, ⟨LieEquiv.ofBijective
    { e₀ with
      map_lie' := fun {x y} => congrArg (CotangentLieAlgebra.mk P _ h) (Subtype.ext
        (hbr' x y).symm) } ⟨hinj, hsurj⟩⟩⟩

end Published3.CotangentLieAlgebraSanity
