import Canon.Lemmas.ComplementaryLemmas.Soergel.GradedTensor
import Canon.RepresentationTheory.Soergel.Classical.Basic
import Mathlib.RingTheory.RingInvo
import Mathlib.RingTheory.TensorProduct.Finite

universe u v u₁ u₂

open CategoryTheory Module TensorProduct LaurentPolynomial

namespace LaurentPolynomial

variable {A : Type*} [CommRing A]

/-- The involution `i` of `A[q, q⁻¹]`, `i(qᵐ) = (-1)ᵐ qᵐ` (the ring map `q ↦ -q`), for any
base `A`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p.105,
unnumbered.
Catalogue: rt-con-involutions-i-z-q-q-1-h. -/
noncomputable def signInvolution : A[T;T⁻¹] →+* A[T;T⁻¹] :=
  eval₂ (C : A →+* A[T;T⁻¹]) (-(isUnit_T (R := A) 1).unit)
/-- A `v`-antilinear anti-involution `ω` of a `ℤ[v^{±1}]`-algebra `H` fixing the generators `b s`:
`ω(xy) = ω(y)ω(x)`, `ω(a x) = ā ω(x)` (`ā = invert a`, `v ↦ v⁻¹`), `ω ∘ ω = id`, `ω(b s) = b s`. For
`H` the Hecke algebra and `b` the KL generators `b_s = H̄_s` it exists and is unique.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered.
Catalogue: rt-def-antiinvolution-hecke-algebra. -/
structure BarAntiInvolution (A H : Type*) [CommRing A] [Ring H] [Algebra A[T;T⁻¹] H]
    {S : Type*} (b : S → H) where
  /-- The map `ω`. -/
  toFun : H → H
  map_add (x y : H) : toFun (x + y) = toFun x + toFun y
  map_mul (x y : H) : toFun (x * y) = toFun y * toFun x
  map_smul (a : A[T;T⁻¹]) (x : H) : toFun (a • x) = invert a • toFun x
  involutive : Function.Involutive toFun
  map_generator (s : S) : toFun (b s) = b s
/-- The ring anti-involution underlying `ω`, as Mathlib's `RingInvo H` (`H ≃+* Hᵐᵒᵖ`, its own
inverse): `x ↦ op (ω x)`. `BarAntiInvolution` adds `map_smul` (`v`-antilinearity) and
`map_generator` to it.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered.
Catalogue: rt-def-antiinvolution-hecke-algebra. -/
def BarAntiInvolution.toRingInvo {H : Type*} [Ring H] [Algebra A[T;T⁻¹] H] {S : Type*}
    {b : S → H} (ω : BarAntiInvolution A H b) : RingInvo H where
  toFun x := MulOpposite.op (ω.toFun x)
  invFun x := ω.toFun x.unop
  left_inv x := ω.involutive x
  right_inv x := MulOpposite.unop_injective (ω.involutive x.unop)
  map_mul' x y := by rw [ω.map_mul, MulOpposite.op_mul]
  map_add' x y := by rw [ω.map_add, MulOpposite.op_add]
  involution' x := ω.involutive x

end LaurentPolynomial
/-- `ι(Σ_w p_w δ_w) = Σ_w (-1)^{ℓ(w)} i(p_w) δ_w` on `W →₀ A[q^{±1}]`, the module underlying `H`
with basis `δ_w`: `ι(qᵐ δ_w) = (-1)^{m+ℓ(w)} qᵐ δ_w`. Additive (the product of `H` is not carried).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p.105,
unnumbered.
Catalogue: rt-con-involutions-i-z-q-q-1-h. -/
noncomputable def CoxeterSystem.heckeSignInvolution {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (A : Type*) [CommRing A] :
    (W →₀ A[T;T⁻¹]) →+ (W →₀ A[T;T⁻¹]) :=
  Finsupp.liftAddHom fun w ↦ (Finsupp.singleAddHom w).comp
    (((-1 : ℤ) ^ cs.length w) • (signInvolution (A := A)).toAddMonoidHom)

namespace Bimodule

section RightDual

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The right `R`-module structure `r • m = (1 ⊗ op r) • m` of an `R`-bimodule. Scoped instance.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules*, §5, unnumbered
(proof of Prop. 5.9).
Catalogue: rt-con-r-linear-dual-duality-functor. -/
abbrev rightModule (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) : Module R B :=
  Module.compHom B ((Algebra.TensorProduct.includeRight (R := k) (A := R)).toRingHom.comp
    (RingEquiv.toOpposite R).toRingHom)
attribute [scoped instance] rightModule
/-- The right `R`-action commutes with the bimodule action (`R ⊗ Rᵐᵒᵖ` is commutative).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules*, §5, unnumbered
(proof of Prop. 5.9).
Catalogue: rt-con-r-linear-dual-duality-functor. -/
theorem right_smulCommClass (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) :
    SMulCommClass R (R ⊗[k] Rᵐᵒᵖ) B where
  smul_comm r x m := by
    change ((1 : R) ⊗ₜ[k] MulOpposite.op r) • x • m = x • ((1 : R) ⊗ₜ[k] MulOpposite.op r) • m
    rw [smul_smul, smul_smul, mul_comm]
attribute [scoped instance] right_smulCommClass
/-- `D B = Hom_{-R}(B, R)`, the right `R`-linear maps `B → R`, an `R`-bimodule by
`(x • f)(m) = f(x • m)`: `(r f)(m) = f(r m)`, `(f r)(m) = f(m r)`. This is the ungraded object
part of `D`: the grading is `rightDualPiece`, the action on morphisms `rightDualFunctor`.
Not claimed: a grading of `D B` for other `B` (the maps can then exceed the sum of the pieces).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules*, §5, unnumbered
(proof of Prop. 5.9).
Catalogue: rt-con-r-linear-dual-duality-functor. -/
noncomputable abbrev rightDual (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ)) :
    ModuleCat.{max u v} (R ⊗[k] Rᵐᵒᵖ) :=
  letI : Module (R ⊗[k] Rᵐᵒᵖ) (B →ₗ[R] R) := Module.compHom _
    (show R ⊗[k] Rᵐᵒᵖ →+* (R ⊗[k] Rᵐᵒᵖ)ᵈᵐᵃ from (RingEquiv.toOpposite _).toRingHom)
  ModuleCat.of _ (B →ₗ[R] R)
/-- `D = Hom_{-R}(-, R)` as a contravariant functor on `R`-bimodules: `D B = rightDual B`, and
`f : B ⟶ B'` goes to precomposition `D B' ⟶ D B`, `g ↦ g ∘ f`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules*, §5, unnumbered
(proof of Prop. 5.9).
Catalogue: rt-con-r-linear-dual-duality-functor. -/
noncomputable def rightDualFunctor :
    (ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ))ᵒᵖ ⥤ ModuleCat.{max u v} (R ⊗[k] Rᵐᵒᵖ) where
  obj B := rightDual B.unop
  map {B B'} f :=
    letI := (rightDual B.unop).isModule
    letI := (rightDual B'.unop).isModule
    ConcreteCategory.ofHom (C := ModuleCat (R ⊗[k] Rᵐᵒᵖ))
    (show rightDual B.unop →ₗ[R ⊗[k] Rᵐᵒᵖ] rightDual B'.unop from
    { toFun g := (show B.unop →ₗ[R] R from g).comp (show B'.unop →ₗ[R] B.unop from
        { toFun := f.unop.hom
          map_add' := map_add f.unop.hom
          map_smul' r m := by
            change f.unop.hom (((1 : R) ⊗ₜ[k] MulOpposite.op r) • m) =
              ((1 : R) ⊗ₜ[k] MulOpposite.op r) • f.unop.hom m
            exact f.unop.hom.map_smul _ m })
      map_add' _ _ := rfl
      map_smul' x g := LinearMap.ext fun m ↦
        congrArg (show B.unop →ₗ[R] R from g) (f.unop.hom.map_smul x m).symm })
  map_id _ := rfl
  map_comp _ _ := rfl
/-- The degree-`i` piece of `D B`: the `f` with `f(Bⱼ) ⊆ R_{i+j}`, so `D(M[ν]) = (DM)[-ν]`.
The source prints no formula (only ⸤der offensichtlichen Z-Graduierung⸥); this choice is ours,
pinned by `D(M[ν]) = (DM)[-ν]` (with `M[ν]ⱼ = M_{j+ν}`) and `D R_x ≅ R_x` (in degree `0`).
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules*, §5, unnumbered
(proof of Prop. 5.9).
Catalogue: rt-con-r-linear-dual-duality-functor. -/
def rightDualPiece (𝒜 : ℤ → Submodule k R) (B : ModuleCat.{v} (R ⊗[k] Rᵐᵒᵖ))
    (ℳ : ℤ → AddSubgroup B) (i : ℤ) : AddSubgroup (rightDual B) where
  carrier := {f | ∀ j m, m ∈ ℳ j → f m ∈ 𝒜 (i + j)}
  add_mem' hf hg j m hm := add_mem (hf j m hm) (hg j m hm)
  zero_mem' _ _ _ := zero_mem _
  neg_mem' hf j m hm := neg_mem (hf j m hm)
/-- An invariant form on a graded bimodule `B` (`GradedBimodule 𝒜`, `R` graded by `𝒜`): a form
`B × B → R` bilinear for the right action, with `⟨r b, b'⟩ = ⟨b, r b'⟩` and of degree zero,
`⟨Bᵢ, Bⱼ⟩ ⊆ R_{i+j}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered.
Catalogue: rt-def-invariant-form-soergel-bimodule. -/
structure InvariantForm (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] (B : GradedBimodule.{u, v} 𝒜)
    where
  /-- The form, bilinear for the right action. -/
  form : B.bimod →ₗ[R] B.bimod →ₗ[R] R
  form_smul_left (r : R) (b b' : B.bimod) :
    form ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • b) b' = form b ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • b')
  form_mem {i j : ℤ} {b b' : B.bimod} : b ∈ B.grading i → b' ∈ B.grading j →
    form b b' ∈ 𝒜 (i + j)

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {B : GradedBimodule.{u, v} 𝒜}

/-- `⟨-,-⟩` is non-degenerate: the induced `B → DB`, `b ↦ ⟨b, -⟩`, is bijective (an isomorphism),
stronger than `⟨b, -⟩ = 0 → b = 0`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-non-degenerate-invariant-form-bimodule. -/
def InvariantForm.IsNondegenerate (F : InvariantForm 𝒜 B) : Prop :=
  Function.Bijective (F.form : B.bimod → rightDual B.bimod)
/-- `R₊`, the ideal of `R` generated by the homogeneous elements of positive degree;
`R̄ = R/R₊`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-not-b-bar-notation. -/
def positiveIdeal (𝒜 : ℤ → Submodule k R) : Ideal R := Ideal.span (⋃ i > 0, (𝒜 i : Set R))
/-- The form on `B̄ = B / B R₊` (`GradedBimodule.bar`) with values in `R̄ = R/R₊`:
`⟨f̄, ḡ⟩ = ⟨f, g⟩ mod R₊`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.3, unnumbered.
Catalogue: rt-def-form-induced-b-bar-invariant-form-b. -/
noncomputable def InvariantForm.barForm (F : InvariantForm 𝒜 B) :
    B.bar →ₗ[R] B.bar →ₗ[R] R ⧸ positiveIdeal 𝒜 :=
  have hP : ∀ n ∈ B.rightPositive, ∀ b, F.form n b ∈ positiveIdeal 𝒜 ∧
      F.form b n ∈ positiveIdeal 𝒜 := by
    intro n hn
    induction hn using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨i, r, b₀, hi, hr, rfl⟩ := hn
      have hr' : r ∈ positiveIdeal 𝒜 := Ideal.subset_span (Set.mem_iUnion₂.2 ⟨i, hi, hr⟩)
      intro b
      show F.form (r • b₀) b ∈ _ ∧ F.form b (r • b₀) ∈ _
      rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul, smul_eq_mul]
      exact ⟨Ideal.mul_mem_right _ _ hr', Ideal.mul_mem_right _ _ hr'⟩
    | zero => intro b; rw [map_zero, LinearMap.zero_apply, map_zero]; exact ⟨zero_mem _, zero_mem _⟩
    | add x y _ _ hx hy =>
      intro b
      rw [map_add, LinearMap.add_apply, map_add]
      exact ⟨add_mem (hx b).1 (hy b).1, add_mem (hx b).2 (hy b).2⟩
    | smul t n _ hn =>
      induction t using TensorProduct.induction_on with
      | zero =>
        intro b
        rw [zero_smul (R ⊗[k] Rᵐᵒᵖ) n]
        simp only [map_zero, LinearMap.zero_apply, zero_mem, and_self]
      | tmul a c =>
        intro b
        have e : (a ⊗ₜ[k] c) • n =
            (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (MulOpposite.unop c • n : B.bimod) := by
          change _ = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] MulOpposite.op c.unop) • n
          rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            MulOpposite.op_unop]
        rw [e, F.form_smul_left, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        have h2 : F.form b ((a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • (c.unop • n : B.bimod)) =
            F.form ((a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • b) (c.unop • n) := (F.form_smul_left a b _).symm
        rw [h2, LinearMap.map_smul, smul_eq_mul]
        exact ⟨Ideal.mul_mem_left _ _ (hn _).1, Ideal.mul_mem_left _ _ (hn _).2⟩
      | add t t' ht ht' =>
        intro b
        rw [add_smul, map_add, LinearMap.add_apply, map_add]
        exact ⟨add_mem (ht b).1 (ht' b).1, add_mem (ht b).2 (ht' b).2⟩
  LinearMap.mk₂ R
    (fun x y ↦ Quotient.liftOn₂' x y
      (fun b b' ↦ Ideal.Quotient.mk (positiveIdeal 𝒜) (F.form b b'))
      fun a₁ a₂ b₁ b₂ h₁ h₂ ↦ by
        rw [Submodule.quotientRel_def] at h₁ h₂
        rw [Ideal.Quotient.eq,
          show F.form a₁ a₂ - F.form b₁ b₂ = F.form (a₁ - b₁) a₂ + F.form b₁ (a₂ - b₂) by
            rw [map_sub, map_sub, LinearMap.sub_apply]; abel]
        exact add_mem (hP _ h₁ a₂).1 (hP _ h₂ b₁).2)
    (fun x₁ x₂ y ↦ by
      induction x₁ using Submodule.Quotient.induction_on with | _ b₁ =>
      induction x₂ using Submodule.Quotient.induction_on with | _ b₂ =>
      induction y using Submodule.Quotient.induction_on with | _ b' =>
      change Ideal.Quotient.mk _ (F.form (b₁ + b₂) b') = Ideal.Quotient.mk _ (F.form b₁ b') +
        Ideal.Quotient.mk _ (F.form b₂ b')
      rw [map_add, LinearMap.add_apply, map_add])
    (fun r x y ↦ by
      induction x using Submodule.Quotient.induction_on with | _ b =>
      induction y using Submodule.Quotient.induction_on with | _ b' =>
      change Ideal.Quotient.mk _ (F.form (r • b) b') = r • Ideal.Quotient.mk _ (F.form b b')
      rw [LinearMap.map_smul, LinearMap.smul_apply, Algebra.smul_def, Algebra.smul_def,
        map_mul, Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply])
    (fun x y₁ y₂ ↦ by
      induction x using Submodule.Quotient.induction_on with | _ b =>
      induction y₁ using Submodule.Quotient.induction_on with | _ b₁ =>
      induction y₂ using Submodule.Quotient.induction_on with | _ b₂ =>
      change Ideal.Quotient.mk _ (F.form b (b₁ + b₂)) = Ideal.Quotient.mk _ (F.form b b₁) +
        Ideal.Quotient.mk _ (F.form b b₂)
      rw [map_add, map_add])
    (fun r x y ↦ by
      induction x using Submodule.Quotient.induction_on with | _ b =>
      induction y using Submodule.Quotient.induction_on with | _ b' =>
      change Ideal.Quotient.mk _ (F.form b (r • b')) = r • Ideal.Quotient.mk _ (F.form b b')
      rw [LinearMap.map_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
        Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply])

end RightDual

section Lusztig

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- `M ↦ M^♯`: `a ⊗ b` acts as `σ(a) ⊗ σ(b)` (left and right multiplication by `σ(r)`); on
morphisms the identity.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.3, unnumbered.
Catalogue: rt-con-functor-m-m-r-isomorphism-s-b-s-1-b-1. -/
noncomputable def twist (σ : R →ₐ[k] R) : ModuleCat.{v} (R ⊗[k] R) ⥤ ModuleCat.{v} (R ⊗[k] R) :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.map σ σ).toRingHom

open scoped GradedBimodule

variable {k : Type v} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜] {W : Type v} [Group W]
  (b : W → GradedBimodule.{u, v} 𝒜) [Soergel.IsHomOrthonormal b k]
  (mul : W → W → GradedBimodule.{u, v} 𝒜) (d : W)

/-- The summand `M ↦ Ě_z^M ⊗ V̌_{z,z⁻¹,d} ⊗ V̌_{d,d,d} ⊗ B_{z⁻¹}` of Lusztig's `D`, a contravariant
functor on graded bimodules with the maps of degree 0. Here `b x = B_x`, `ˇ` is the `k`-dual,
`E_z^M = Hom(B_z, M)` and `V_{x,y,z} = E_{z⁻¹}^{B_x • B_y}`; the bimodules `mul x y = B_x • B_y` (in
the source the truncated product `(B_x B_y)^a`) are data. A map `M ⟶ M'` acts on `Ě_z^M` by the
transpose of `Hom(B_z, M) → Hom(B_z, M')` and by the identity on the other factors.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.19, unnumbered.
Catalogue: rt-con-contravariant-duality-functor-d-c-1. -/
noncomputable def lusztigDualSummand (z : W) :
    (GradedBimodule.{u, v} 𝒜)ᵒᵖ ⥤ GradedBimodule.{u, v} 𝒜 :=
  { obj M := ModuleCat.of k (Dual k (Soergel.coefficientSpace b k z M.unop) ⊗[k]
      (Dual k (Soergel.coefficientSpace b k d⁻¹ (mul z z⁻¹)) ⊗[k]
        Dual k (Soergel.coefficientSpace b k d⁻¹ (mul d d))))
    map f := ModuleCat.ofHom ((Linear.rightComp k (b z) f.unop).dualMap.rTensor _)
    map_id M := ModuleCat.hom_ext (TensorProduct.ext' fun φ v ↦ congrArg (· ⊗ₜ[k] v)
      (LinearMap.ext fun g ↦ congrArg φ (Category.comp_id g)))
    map_comp f f' := ModuleCat.hom_ext (TensorProduct.ext' fun φ v ↦ congrArg (· ⊗ₜ[k] v)
      (LinearMap.ext fun g ↦ congrArg φ (Category.assoc g f'.unop f.unop).symm)) } ⋙
    ComplementaryLemmas.GradedTensor.tensor (b z⁻¹)

/-- `DM = ⨁_{z ∈ Z} Ě_z^M ⊗ V̌_{z,z⁻¹,d} ⊗ V̌_{d,d,d} ⊗ B_{z⁻¹}`, a graded bimodule, the direct sum of
the values of `lusztigDualSummand`; in the source `Z = Γ⁻¹ ∩ Γ` for a left cell `Γ` and `d` is the
distinguished involution in `Γ`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.19, unnumbered.
Catalogue: rt-con-contravariant-duality-functor-d-c-1. -/
noncomputable def lusztigDual (Z : Set W) (M : GradedBimodule.{u, v} 𝒜) :
    GradedBimodule.{u, v} 𝒜 :=
  (ComplementaryLemmas.GradedTensor.directSumFunctor fun z : Z ↦ lusztigDualSummand b mul d z).obj
    (Opposite.op M)

attribute [local instance] ComplementaryLemmas.GradedTensor.hasFiniteBiproducts

/-- Lusztig's contravariant functor `D : C^Z → C^Z`, `M ↦ lusztigDual b mul d Z M`, acting on each
summand by `lusztigDualSummand`. `C^Z` are the finite direct sums of the `B_x` with `x ∈ Z`, for `Z`
closed under inverses (`hZ`) and `C^Z` under `•` (`hmul`), with `d ∈ Z`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §18.19, unnumbered.
Catalogue: rt-con-contravariant-duality-functor-d-c-1. -/
noncomputable def lusztigDualFunctor {Z : Set W} (hZ : ∀ z ∈ Z, z⁻¹ ∈ Z) (hd : d ∈ Z)
    (hmul : ∀ x ∈ Z, ∀ y ∈ Z, Soergel.finiteSums b Z (mul x y)) :
    (Soergel.FiniteSumCat b Z)ᵒᵖ ⥤ Soergel.FiniteSumCat b Z :=
  ObjectProperty.lift _ ((Soergel.finiteSums b Z).ι.op ⋙
      ComplementaryLemmas.GradedTensor.directSumFunctor fun z : Z ↦ lusztigDualSummand b mul d z)
    fun M ↦ by
      have h {N : GradedBimodule.{u, v} 𝒜} (hN : Soergel.finiteSums b Z N) (w : W) :
          Module.Free k (Dual k (b w ⟶ N)) ∧ Module.Finite k (Dual k (b w ⟶ N)) := by
        have ⟨_, _⟩ := ComplementaryLemmas.FiniteSums.free_finite_hom_of_finiteSums k hN w
        exact ⟨inferInstance, inferInstance⟩
      have ⟨_, _⟩ := h (hmul d hd d hd) d⁻¹
      refine ComplementaryLemmas.GradedTensor.finiteSums_directSum b (fun z : Z ↦ (z : W)⁻¹)
        (fun z ↦ hZ z z.2) (fun z ↦ ModuleCat.of k (Dual k (b z ⟶ M.unop.obj) ⊗[k]
          (Dual k (b d⁻¹ ⟶ mul z (z : W)⁻¹) ⊗[k] Dual k (b d⁻¹ ⟶ mul d d)))) (fun z ↦ ?_)
        (fun z ↦ ?_) ?_
      · have ⟨_, _⟩ := h M.unop.property z
        have ⟨_, _⟩ := h (hmul z z.2 _ (hZ z z.2)) d⁻¹
        infer_instance
      · have ⟨_, _⟩ := h M.unop.property z
        have ⟨_, _⟩ := h (hmul z z.2 _ (hZ z z.2)) d⁻¹
        infer_instance
      · refine ((ComplementaryLemmas.FiniteSums.finite_nontrivial_hom k M.unop.property).preimage
          Subtype.val_injective.injOn).subset fun z hz ↦ ?_
        by_contra hM
        have := not_nontrivial_iff_subsingleton.1 hM
        exact not_subsingleton_iff_nontrivial.2 hz inferInstance

end Lusztig

end Bimodule

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- `f_x : R_x^♯ → R_y`, `r ↦ ι⁻¹(r)`, for `y = ι⁻¹(x)`, i.e. `y(r) = ι⁻¹(x(ι r))` (`hxy`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.4, unnumbered.
Catalogue: rt-con-isomorphism-f-x-r-x-r-1. -/
noncomputable def standardTwist (ι : (SymmetricAlgebra k (Dual k h)) ≃ₐ[k] (SymmetricAlgebra k
    (Dual k h))) {x y : W}
    (hxy : ∀ r, ι.symm (P.polyAction cs x (ι r)) = P.polyAction cs y r) :
    (Bimodule.twist ι.toAlgHom).obj (ModuleCat.of _ (P.StandardBimodule cs x)) ⟶
      ModuleCat.of _ (P.StandardBimodule cs y) :=
  ConcreteCategory.ofHom (C := ModuleCat ((SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k
      (Dual k h)))) (show (Bimodule.twist ι.toAlgHom).obj
      (ModuleCat.of _ (P.StandardBimodule cs x)) →ₗ[(SymmetricAlgebra k (Dual k h)) ⊗[k]
          (SymmetricAlgebra k (Dual k h))]
        ModuleCat.of _ (P.StandardBimodule cs y) from
    { toFun m := (ι.symm (show (SymmetricAlgebra k (Dual k h)) from m) : (SymmetricAlgebra k (Dual
        k h)))
      map_add' m m' := map_add ι.symm (show (SymmetricAlgebra k (Dual k h)) from m) (show
          (SymmetricAlgebra k (Dual k h)) from m')
      map_smul' t m := by
        show ι.symm (Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
            (P.polyAction cs x)
          (Algebra.TensorProduct.map ι.toAlgHom ι.toAlgHom t) * (show (SymmetricAlgebra k (Dual k
              h)) from m)) =
            Algebra.TensorProduct.productMap (AlgHom.id k (SymmetricAlgebra k (Dual k h)))
                (P.polyAction cs y) t *
              ι.symm (show (SymmetricAlgebra k (Dual k h)) from m)
        rw [map_mul]
        congr 1
        refine AlgHom.congr_fun (φ₁ := (ι.symm.toAlgHom.comp ((Algebra.TensorProduct.productMap
          (AlgHom.id k (SymmetricAlgebra k (Dual k h))) (P.polyAction cs x)).comp
              (Algebra.TensorProduct.map ι.toAlgHom
            ι.toAlgHom)))) (Algebra.TensorProduct.ext' fun a b ↦ ?_) t
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.productMap_apply_tmul,
          AlgHom.coe_id, id_eq, map_mul, AlgEquiv.symm_apply_apply, hxy] })
/-- `f₀ ⊗ ⋯ ⊗ fₙ₋₁ ↦ σ(f₀) ⊗ ⋯ ⊗ σ(fₙ₋₁)` on `R^{⊗n}`, the algebra map through which `ω_s` is
defined (`n = 2`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.3, unnumbered.
Catalogue: rt-con-functor-m-m-r-isomorphism-s-b-s-1-b-1. -/
noncomputable def tensorPowerMap (σ : (SymmetricAlgebra k (Dual k h)) →ₐ[k] (SymmetricAlgebra k
    (Dual k h))) (n : ℕ) :
    (PiTensorProduct k fun _ : Fin n ↦ (SymmetricAlgebra k (Dual k h))) →ₐ[k] PiTensorProduct k fun
        _ : Fin n ↦ (SymmetricAlgebra k (Dual k h)) :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin n) (PiTensorProduct k fun _ : Fin n ↦ (SymmetricAlgebra k
        (Dual k h)))).compLinearMap
      fun i ↦ ((PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) i).comp
          σ).toLinearMap)
    (by
      simp only [AlgHom.comp_toLinearMap, MultilinearMap.compLinearMap_apply, Pi.one_apply,
        LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, map_one,
        PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_one,
        MultilinearMap.mkPiAlgebra_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact one_pow _)
    (fun x y ↦ by
      simp only [AlgHom.comp_toLinearMap, MultilinearMap.compLinearMap_apply, Pi.mul_apply,
        LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply, map_mul,
        PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        MultilinearMap.mkPiAlgebra_apply, Pi.mulSingle_mul, ← PiTensorProduct.tprod_mul_tprod,
        Finset.prod_mul_distrib])
/-- `ω_s : B_s ≅ B_{s'}^♯` (twist by `ι`), `x ⊗ y ↦ ι(x) ⊗ ι(y)`: the map induced on the quotient
`B_s` of `R ⊗ R` by `ι ⊗ ι` (`tensorPowerMap`), for `ι(R^s) = R^{s'}` (`hι`; in the source
`s' = ι(s)`). It is the bimodule isomorphism fixing `1 ⊗ 1`, so `ω_s(r f r') = ι(r) ω_s(f) ι(r')`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.3, unnumbered.
Catalogue: rt-con-functor-m-m-r-isomorphism-s-b-s-1-b-1. -/
noncomputable def bottSamelsonTwist (ι : (SymmetricAlgebra k (Dual k h)) ≃ₐ[k] (SymmetricAlgebra k
    (Dual k h))) {s s' : B}
    (hι : ∀ f, ι f ∈ P.invariantSubalgebra cs s' ↔ f ∈ P.invariantSubalgebra cs s) :
    ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) ≅
      (Bimodule.twist ι.toAlgHom).obj (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s'])) :=
  have single (σ : (SymmetricAlgebra k (Dual k h)) →ₐ[k] (SymmetricAlgebra k (Dual k h))) (i : Fin
      2) (f : (SymmetricAlgebra k (Dual k h))) :
      tensorPowerMap σ 2 (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k
          h))) i f) =
        PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) i (σ f) := by
    simp only [tensorPowerMap, AlgHom.comp_toLinearMap, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
      Function.comp_apply, MultilinearMap.mkPiAlgebra_apply]
    rw [Fintype.prod_eq_single i fun j hj ↦ by
      rw [Pi.mulSingle_eq_of_ne hj, map_one, Pi.mulSingle_one, ← PiTensorProduct.one_def],
      Pi.mulSingle_eq_same]
  have hle (σ : (SymmetricAlgebra k (Dual k h)) →ₐ[k] (SymmetricAlgebra k (Dual k h))) (a b : B)
      (hσ : ∀ f ∈ P.invariantSubalgebra cs a, σ f ∈ P.invariantSubalgebra cs b) :
      P.bottSamelsonIdeal cs [a] ≤ (P.bottSamelsonIdeal cs [b]).comap (tensorPowerMap σ 2) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, f, hf, rfl⟩
    have e (c : B) (j : Fin [c].length) : [c][j] = c := by
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.getElem_fin,
        Fin.val_eq_zero, List.getElem_cons_zero]
    rw [e] at hf
    change tensorPowerMap σ 2 (PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ (SymmetricAlgebra
        k (Dual k h))) i.castSucc f -
      PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ (SymmetricAlgebra k (Dual k h))) i.succ f)
          ∈ P.bottSamelsonIdeal cs [b]
    rw [map_sub, single, single]
    exact Ideal.subset_span ⟨i, σ f, (e b i).symm ▸ hσ f hf, rfl⟩
  have hT (σ : (SymmetricAlgebra k (Dual k h)) →ₐ[k] (SymmetricAlgebra k (Dual k h))) (t :
      (SymmetricAlgebra k (Dual k h)) ⊗[k] (SymmetricAlgebra k (Dual k h))) :
      tensorPowerMap σ 2 (Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) 0)
        (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) (Fin.last 1))
            t) =
      Algebra.TensorProduct.productMap (PiTensorProduct.singleAlgHom (A := fun _ ↦
          (SymmetricAlgebra k (Dual k h))) 0)
        (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) (Fin.last 1))
        (Algebra.TensorProduct.map σ σ t) := by
    refine AlgHom.congr_fun (φ₁ := (tensorPowerMap σ 2).comp (Algebra.TensorProduct.productMap
        (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) 0)
        (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) (Fin.last 1))))
      (φ₂ := (Algebra.TensorProduct.productMap (PiTensorProduct.singleAlgHom (A := fun _ ↦
          (SymmetricAlgebra k (Dual k h))) 0)
        (PiTensorProduct.singleAlgHom (A := fun _ ↦ (SymmetricAlgebra k (Dual k h))) (Fin.last
            1))).comp
          (Algebra.TensorProduct.map σ σ))
      (Algebra.TensorProduct.ext' fun a b ↦ ?_) t
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.map_tmul, map_mul, single]
  have hTT (σ τ : (SymmetricAlgebra k (Dual k h)) →ₐ[k] (SymmetricAlgebra k (Dual k h))) (hστ : ∀
      f, τ (σ f) = f) (t) :
      tensorPowerMap τ 2 (tensorPowerMap σ 2 t) = t := by
    have e : (tensorPowerMap τ 2).comp (tensorPowerMap σ 2) = AlgHom.id k _ :=
      PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun f ↦ by
        show tensorPowerMap τ 2 (tensorPowerMap σ 2 (PiTensorProduct.singleAlgHom i f)) = _
        rw [single, single, hστ]
        rfl
    exact AlgHom.congr_fun e t
  let fwd := Ideal.quotientMap (P.bottSamelsonIdeal cs [s'])
    (tensorPowerMap ι.toAlgHom 2).toRingHom (hle _ s s' fun f hf ↦ (hι f).2 hf)
  let bwd := Ideal.quotientMap (P.bottSamelsonIdeal cs [s])
    (tensorPowerMap ι.symm.toAlgHom 2).toRingHom (hle _ s' s fun f hf ↦ (hι _).1
      (show ι (ι.symm f) ∈ _ by rw [AlgEquiv.apply_symm_apply]; exact hf))
  LinearEquiv.toModuleIso (X₁ := P.BottSamelson cs [s])
    (X₂ := (Bimodule.twist ι.toAlgHom).obj (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s'])))
    (m₂ := ModuleCat.isModule _)
    { toFun m := fwd m
      invFun m := bwd m
      map_add' := map_add fwd
      map_smul' t m := by
        change fwd ((show P.BottSamelson cs [s] from Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])
          (Algebra.TensorProduct.productMap _ _ t)) * m) =
          (show P.BottSamelson cs [s'] from Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s'])
            (Algebra.TensorProduct.productMap _ _
              (Algebra.TensorProduct.map ι.toAlgHom ι.toAlgHom t))) *
            (show P.BottSamelson cs [s'] from fwd m)
        refine (map_mul fwd _ m).trans ?_
        exact congrArg (· * fwd m) (congrArg (Ideal.Quotient.mk _) (hT _ t))
      left_inv m := by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective m
        show Ideal.Quotient.mk _ (tensorPowerMap _ 2 (tensorPowerMap _ 2 t)) = _
        rw [hTT _ _ (fun f ↦ ι.symm_apply_apply f)]
      right_inv m := by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective m
        show Ideal.Quotient.mk _ (tensorPowerMap _ 2 (tensorPowerMap _ 2 t)) = _
        rw [hTT _ _ (fun f ↦ ι.apply_symm_apply f)] }
/-- Lusztig's `ι`: a diagram automorphism `π` of `S` (`m_{π s, π t} = m_{s,t}`) and a linear
automorphism `ι` of `𝔥^*` with `ι(α_s) = α_{π(s)}`, `ι(s · ξ) = π(s) · ι(ξ)` for the simple
reflections `s · ξ = ξ - ⟨α_s^∨, ξ⟩ α_s` (so `ι(w · ξ) = ι(w) · ι(ξ)` on `W`) and `ιⁿ = 1` for an
order `n ≥ 1`; `ι` on `R = Sym(𝔥^*)` is the induced graded automorphism `TwistDatum.aut`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered.
Catalogue: rt-con-canonically-normalized-isomorphism-x-b-x-b-x. -/
structure TwistDatum (P : M.Realization k h) where
  /-- The linear map `ι` on `𝔥^*`. -/
  dualAut : Dual k h ≃ₗ[k] Dual k h
  /-- The diagram automorphism `s ↦ ι(s)` of `S`. -/
  perm : Equiv.Perm B
  perm_matrix (s t : B) : M (perm s) (perm t) = M s t
  dualAut_root (s : B) : dualAut (P.root s) = P.root (perm s)
  dualAut_reflection (s : B) (ξ : Dual k h) :
    dualAut ((preReflection (P.coroot s) (P.root s)).dualMap ξ) =
      (preReflection (P.coroot (perm s)) (P.root (perm s))).dualMap (dualAut ξ)
  /-- The order `n` of `ι`. -/
  order : ℕ
  order_pos : 0 < order
  dualAut_pow : dualAut ^ order = 1
/-- `ι` on `R = Sym(𝔥^*)`: the algebra automorphism induced by the linear `ι` on `𝔥^*`, the
`SymmetricAlgebra.lift` of `ξ ↦ ι(ξ)` (as `CoxeterSystem.PolynomialRealization.polynomialAut`);
it is graded, so it preserves `R_{>0}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered.
Catalogue: rt-con-canonically-normalized-isomorphism-x-b-x-b-x. -/
noncomputable def TwistDatum.aut (ι : P.TwistDatum) : (SymmetricAlgebra k (Dual k h)) ≃ₐ[k]
    (SymmetricAlgebra k (Dual k h)) :=
  AlgEquiv.ofAlgHom (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ι.dualAut.toLinearMap))
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ι.dualAut.symm.toLinearMap))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
      show SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ι.dualAut.toLinearMap)
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ι.dualAut.symm.toLinearMap)
          (SymmetricAlgebra.ι k _ ξ)) = SymmetricAlgebra.ι k _ ξ
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply]))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ by
      show SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ι.dualAut.symm.toLinearMap)
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι k _ ∘ₗ ι.dualAut.toLinearMap)
          (SymmetricAlgebra.ι k _ ξ)) = SymmetricAlgebra.ι k _ ξ
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]))

end CoxeterMatrix.Realization
