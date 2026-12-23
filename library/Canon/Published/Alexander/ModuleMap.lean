import Canon.Published.Alexander.ModuleClass

/-!
# Linear maps between Alexander modules

Let `φ : G → ℤ` be a surjective homomorphism of groups. The Alexander module of `(G, φ)` is the
abelianised kernel of `φ`, with the variable `T` of the Laurent polynomials acting as conjugation
by an element over the generator `1`. A linear map out of it is therefore the same as a
homomorphism out of the kernel that turns conjugation by `g` into multiplication by `T ^ φ g`, and
homomorphisms of groups over the integers induce linear maps of Alexander modules.

## Main definitions

* `Published.Alexander.Module.lift φ hφ`: the universal property of the Alexander module.
* `Published.Alexander.Module.map hφ hψ f hf`: the linear map of Alexander modules induced by a
  homomorphism `f` with `ψ ∘ f = φ`.
* `Published.Alexander.Module.congr hφ hψ e he`: the linear equivalence of Alexander modules
  induced by an isomorphism `e` with `ψ ∘ e = φ`.
-/

open LaurentPolynomial

namespace Published.Alexander.Module

variable {G H : Type*} [Group G] [Group H]

/-- Every element of the Alexander module is the class of an element of the kernel. -/
theorem mk_surjective (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    Function.Surjective (mk φ hφ) :=
  QuotientGroup.mk_surjective (s := commutator φ.ker)

/-- The power `T ^ φ g` acts on the classes as conjugation by `g`. -/
theorem T_smul_mk (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (g : G) (k : φ.ker) :
    (T (φ g).toAdd : ℤ[T;T⁻¹]) • mk φ hφ (.ofMul k) =
      mk φ hφ (.ofMul (MulAut.conjNormal g k)) := by
  change AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization φ.ker))) ℤ
    (Alexander.deckAction φ hφ) (T (φ g).toAdd) (Additive.ofMul (Abelianization.of k)) = _
  have h : (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm (φ g) = QuotientGroup.mk g :=
    (MulEquiv.symm_apply_eq _).2 rfl
  rw [T, AddMonoidAlgebra.lift_single, one_smul, ofAdd_toAdd, Alexander.deckAction,
    MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, h]
  rfl

/-- An additive map out of the Alexander module that turns conjugation by `g` into multiplication
by `T ^ φ g` is linear over the Laurent polynomials. -/
theorem map_smul_of_conj (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) {M : Type*}
    [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (F : Alexander.Module φ hφ →+ M)
    (hF : ∀ (g : G) (k : φ.ker), F (mk φ hφ (.ofMul (MulAut.conjNormal g k))) =
      (T (φ g).toAdd : ℤ[T;T⁻¹]) • F (mk φ hφ (.ofMul k)))
    (p : ℤ[T;T⁻¹]) (x : Alexander.Module φ hφ) : F (p • x) = p • F x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | C_mul_T n a =>
    obtain ⟨g, hg⟩ := hφ (.ofAdd n)
    obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
    have h := hF g k.toMul
    rw [← T_smul_mk, hg] at h
    rw [show (C a : ℤ[T;T⁻¹]) = (a : ℤ[T;T⁻¹]) from eq_intCast C a, mul_smul, mul_smul,
      Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
    exact congrArg (a • ·) h

/-- The universal property of the Alexander module: for a module `M` over the Laurent polynomials,
the homomorphisms `f` from the kernel of `φ` to `M` with `f (g * k * g⁻¹) = T ^ φ g • f k` for all
`g` correspond to the linear maps from the Alexander module to `M`; the linear map sends the class
of `k` to `f k`.

See more: standard textbooks -/
noncomputable def lift (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) {M : Type*}
    [AddCommGroup M] [Module ℤ[T;T⁻¹] M] :
    {f : Additive φ.ker →+ M // ∀ (g : G) (k : φ.ker),
      f (.ofMul (MulAut.conjNormal g k)) = (T (φ g).toAdd : ℤ[T;T⁻¹]) • f (.ofMul k)} ≃
    (Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M) where
  toFun f :=
    let F : Additive (Abelianization φ.ker) →+ M :=
      MonoidHom.toAdditiveLeft (Abelianization.lift (AddMonoidHom.toMultiplicativeRight f.1))
    { F with map_smul' := map_smul_of_conj φ hφ F f.2 }
  invFun F := ⟨F.toAddMonoidHom.comp (mk φ hφ), fun g k => by simp [← T_smul_mk]⟩
  left_inv f := by
    ext k
    rfl
  right_inv F := by
    ext x
    obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
    rfl

/-- The homomorphism from the kernel of `φ` to the kernel of `ψ` induced by a homomorphism `f`
with `ψ ∘ f = φ`. -/
def kerMap {φ : G →* Multiplicative ℤ} {ψ : H →* Multiplicative ℤ} (f : G →* H)
    (hf : ψ.comp f = φ) : φ.ker →* ψ.ker :=
  (f.domRestrict φ.ker).codRestrict ψ.ker fun k => (DFunLike.congr_fun hf k.1).trans k.2

/-- The map of the kernels turns conjugation by `g` into conjugation by `f g`. -/
theorem mk_kerMap_conj {φ : G →* Multiplicative ℤ} {ψ : H →* Multiplicative ℤ}
    (hψ : Function.Surjective ψ) (f : G →* H) (hf : ψ.comp f = φ) (g : G) (k : φ.ker) :
    mk ψ hψ (.ofMul (kerMap f hf (MulAut.conjNormal g k))) =
      (T (φ g).toAdd : ℤ[T;T⁻¹]) • mk ψ hψ (.ofMul (kerMap f hf k)) := by
  subst hf
  refine .trans ?_ (T_smul_mk ψ hψ (f g) (kerMap f rfl k)).symm
  refine congrArg (fun x => mk ψ hψ (.ofMul x)) (Subtype.ext ?_)
  change f (g * k * g⁻¹) = f g * f k * (f g)⁻¹
  simp

/-- The linear map of Alexander modules induced by a homomorphism of groups `f : G → H` over the
integers, that is, with `ψ ∘ f = φ`: it sends the class of `k` to the class of `f k`.

See more: standard textbooks -/
noncomputable def map {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ) (f : G →* H) (hf : ψ.comp f = φ) :
    Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] Alexander.Module ψ hψ :=
  lift φ hφ ⟨(mk ψ hψ).comp (MonoidHom.toAdditive (kerMap f hf)), mk_kerMap_conj hψ f hf⟩

/-- An isomorphism and its inverse induce inverse linear maps. -/
theorem map_symm_map {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ) (e : G ≃* H)
    (he : ψ.comp e.toMonoidHom = φ) (he' : φ.comp e.symm.toMonoidHom = ψ)
    (x : Alexander.Module φ hφ) :
    map hψ hφ e.symm.toMonoidHom he' (map hφ hψ e.toMonoidHom he x) = x := by
  obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
  exact congrArg (mk φ hφ) (Subtype.ext (e.symm_apply_apply k.toMul.1))

/-- The linear equivalence of Alexander modules induced by an isomorphism of groups `e : G ≃ H`
over the integers, that is, with `ψ ∘ e = φ`: the Alexander module is an invariant of the pair of
a group and its homomorphism onto the integers.

See more: standard textbooks -/
noncomputable def congr {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ) (e : G ≃* H)
    (he : ψ.comp e.toMonoidHom = φ) :
    Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module ψ hψ :=
  have he' : φ.comp e.symm.toMonoidHom = ψ := by subst he; ext; simp
  { map hφ hψ e.toMonoidHom he with
    invFun := map hψ hφ e.symm.toMonoidHom he'
    left_inv := map_symm_map hφ hψ e he he'
    right_inv := map_symm_map hψ hφ e.symm he' he }

end Published.Alexander.Module
