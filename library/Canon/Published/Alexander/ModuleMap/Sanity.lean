import Canon.Lemmas.Alexander.Split
import Canon.Published.Alexander.ModuleMap
import Canon.Published.Alexander.Witnesses.TrefoilGroup

/-!
# Tests for the linear maps between Alexander modules
-/

namespace Published.Alexander.Module.Sanity

open LaurentPolynomial

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The linear map given by the universal property sends the class of `k` to the value at `k`, and
no other linear map does. -/
theorem lift_eq_iff (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) {M : Type*}
    [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (f : Additive φ.ker →+ M)
    (hf : ∀ (g : G) (k : φ.ker),
      f (.ofMul (MulAut.conjNormal g k)) = (T (φ g).toAdd : ℤ[T;T⁻¹]) • f (.ofMul k))
    (F : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M) :
    lift φ hφ ⟨f, hf⟩ = F ↔ ∀ k : φ.ker, F (mk φ hφ (.ofMul k)) = f (.ofMul k) := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    ext x
    obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
    exact (h k.toMul).symm

/-! ### Functoriality -/

/-- The induced map sends the class of `k` to the class of `f k`. -/
theorem map_mk {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ) (f : G →* H) (hf : ψ.comp f = φ)
    (k : φ.ker) (l : ψ.ker) (h : f k = l) :
    map hφ hψ f hf (mk φ hφ (.ofMul k)) = mk ψ hψ (.ofMul l) :=
  congrArg (fun x => mk ψ hψ (.ofMul x)) (Subtype.ext h)

/-- The identity of the group induces the identity of the Alexander module. -/
theorem map_id {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ) :
    map hφ hφ (MonoidHom.id G) rfl = LinearMap.id := by
  ext x
  obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
  rfl

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ)
    {χ : K →* Multiplicative ℤ} (hχ : Function.Surjective χ) (f : G →* H) (hf : ψ.comp f = φ)
    (g : H →* K) (hg : χ.comp g = ψ) :
    map hφ hχ (g.comp f) (by rw [← MonoidHom.comp_assoc, hg, hf]) =
      map hψ hχ g hg ∘ₗ map hφ hψ f hf := by
  ext x
  obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
  rfl

/-- A surjective homomorphism induces a surjective map. -/
theorem map_surjective {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ) (f : G →* H) (hf : ψ.comp f = φ)
    (h : Function.Surjective f) : Function.Surjective (map hφ hψ f hf) := by
  intro y
  obtain ⟨k, rfl⟩ := mk_surjective ψ hψ y
  obtain ⟨g, hg⟩ := h k.toMul
  exact ⟨mk φ hφ (.ofMul ⟨g, (DFunLike.congr_fun hf g).symm.trans
    ((congrArg ψ hg).trans k.toMul.2)⟩), map_mk hφ hψ f hf _ k.toMul hg⟩

/-- A linear map `u : M → N` over the Laurent polynomials is the map induced by the homomorphism
`M ⋊ ℤ → N ⋊ ℤ`, `(x, n) ↦ (u x, n)`, when the Alexander modules of these groups are identified
with `M` and `N`. -/
theorem map_split {M N : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [AddCommGroup N]
    [Module ℤ[T;T⁻¹] N] (u : M →ₗ[ℤ[T;T⁻¹]] N) (x : M) :
    _root_.Alexander.Module.ofSplitModule N
      (map SemidirectProduct.rightHom_surjective SemidirectProduct.rightHom_surjective
        (SemidirectProduct.map u.toAddMonoidHom.toMultiplicative (MonoidHom.id _) fun n => by
          ext y
          exact u.map_smul (T n.toAdd) y) rfl
        ((_root_.Alexander.Module.ofSplitModule M).symm x)) = u x := by
  obtain ⟨x, rfl⟩ := (_root_.Alexander.Module.ofSplitModule M).surjective x
  rw [LinearEquiv.symm_apply_apply]
  induction x using _root_.Alexander.Module.induction_on with
  | h k => rfl

/-- Conjugation by an element `g` of the group induces multiplication by `T ^ φ g`. -/
theorem congr_conj (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) (g : G)
    (x : Alexander.Module φ hφ) :
    congr hφ hφ (MulAut.conj g) (by ext; simp) x = (T (φ g).toAdd : ℤ[T;T⁻¹]) • x := by
  obtain ⟨k, rfl⟩ := mk_surjective φ hφ x
  exact (T_smul_mk φ hφ g k.toMul).symm

/-- The linear equivalence induced by an isomorphism is the linear map that it induces as a
homomorphism. -/
theorem congr_apply {φ : G →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : H →* Multiplicative ℤ} (hψ : Function.Surjective ψ) (e : G ≃* H)
    (he : ψ.comp e.toMonoidHom = φ) (x : Alexander.Module φ hφ) :
    congr hφ hψ e he x = map hφ hψ e.toMonoidHom he x :=
  rfl

/-! ### Representations in a semidirect product -/

/-- A homomorphism from `G` to the semidirect product `M ⋊ ℤ`, where `n` acts on the module `M` as
multiplication by `T ^ n`, whose second component is `φ` restricts to a linear map from the
Alexander module to `M`. -/
theorem existsUnique_of_semidirectProduct (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]
    (θ : Multiplicative ℤ →* MulAut (Multiplicative M))
    (hθ : ∀ n x, θ n x = .ofAdd ((T n.toAdd : ℤ[T;T⁻¹]) • x.toAdd))
    (ρ : G →* Multiplicative M ⋊[θ] Multiplicative ℤ) (hρ : ∀ g, (ρ g).right = φ g) :
    ∃! F : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M,
      ∀ k : φ.ker, F (mk φ hφ (.ofMul k)) = (ρ k).left.toAdd := by
  have h1 : ∀ k : φ.ker, (ρ k).right = 1 := fun k => (hρ k).trans k.2
  let f : Additive φ.ker →+ M :=
    { toFun k := (ρ k.toMul).left.toAdd
      map_zero' := by simp
      map_add' k l := by simp [h1] }
  have hf : ∀ (g : G) (k : φ.ker),
      f (.ofMul (MulAut.conjNormal g k)) = (T (φ g).toAdd : ℤ[T;T⁻¹]) • f (.ofMul k) := by
    intro g k
    have h : (ρ (g * k * g⁻¹) * ρ g).left = (ρ g * ρ k).left := by simp [← map_mul]
    have h2 : φ (g * k * g⁻¹) = 1 := (MonoidHom.normal_ker φ).conj_mem k k.2 g
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hρ, hρ, h2, map_one,
      MulAut.one_apply, mul_comm, mul_right_inj, hθ] at h
    exact h
  refine ⟨lift φ hφ ⟨f, hf⟩, (lift_eq_iff φ hφ f hf _).1 rfl, fun F hF => ?_⟩
  exact ((lift_eq_iff φ hφ f hf F).2 hF).symm


/-! ### The trefoil -/

/-- For every element `m` of a module over the Laurent polynomials that `T ^ 2 - T + 1` kills there
is a linear map from the Alexander module of the group `⟨x, y | x y x = y x y⟩` of the trefoil that
sends the class of `x y⁻¹` to `m`. -/
theorem exists_linearMap_trefoil {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] (m : M)
    (hm : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) • m = 0) :
    ∃ F : Alexander.Module Trefoil.degree Trefoil.degree_surjective →ₗ[ℤ[T;T⁻¹]] M,
      F (mk Trefoil.degree Trefoil.degree_surjective (.ofMul Trefoil.quotient)) = m := by
  obtain ⟨ρ, hρ, h⟩ := Trefoil.exists_semidirectProduct hm
  obtain ⟨F, hF, -⟩ := existsUnique_of_semidirectProduct Trefoil.degree Trefoil.degree_surjective
    (Trefoil.powT M) Trefoil.powT_apply ρ hρ
  exact ⟨F, (hF Trefoil.quotient).trans (congrArg Multiplicative.toAdd h)⟩

/-- The polynomial `T ^ 2 - T + 1` generates the annihilator of the class of `x y⁻¹` in the
Alexander module of the trefoil. -/
theorem smul_mk_trefoil_eq_zero_iff (p : ℤ[T;T⁻¹]) :
    p • mk Trefoil.degree Trefoil.degree_surjective (.ofMul Trefoil.quotient) = 0 ↔
      T 2 - T 1 + 1 ∣ p := by
  constructor
  · intro h
    obtain ⟨F, hF⟩ := exists_linearMap_trefoil
      (M := ℤ[T;T⁻¹] ⧸ Ideal.span {(T 2 - T 1 + 1 : ℤ[T;T⁻¹])}) (Submodule.Quotient.mk 1) (by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one]
        exact Ideal.mem_span_singleton_self _)
    have h1 := congrArg F h
    rw [map_smul, hF, map_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul, mul_one] at h1
    exact Ideal.mem_span_singleton.1 h1
  · rintro ⟨q, rfl⟩
    have h1 := T_smul_mk Trefoil.degree Trefoil.degree_surjective (.of 1) Trefoil.quotient
    have h2 := T_smul_mk Trefoil.degree Trefoil.degree_surjective (.of 1 ^ 2) Trefoil.quotient
    rw [map_pow, Trefoil.degree_of, ← ofAdd_nsmul] at h2
    rw [Trefoil.degree_of] at h1
    rw [mul_comm, mul_smul, add_smul, sub_smul, one_smul]
    refine (congrArg (q • ·) ((congrArg₂ (· - · + _) h2 h1).trans ?_)).trans (smul_zero q)
    rw [← map_sub, ← map_add]
    refine (congrArg (mk _ _) ?_).trans (map_zero _)
    exact (congrArg (· * _) (div_eq_mul_inv (G := Trefoil.degree.ker) _ _)).trans
      Trefoil.conj_quotient

/-- The exchange of the two generators `x` and `y` of the group of the trefoil sends the class of
`x y⁻¹` in the Alexander module to its negative. -/
theorem congr_swap_trefoil :
    congr Trefoil.degree_surjective Trefoil.degree_surjective Trefoil.swap Trefoil.degree_comp_swap
        (mk Trefoil.degree Trefoil.degree_surjective (.ofMul Trefoil.quotient)) =
      -mk Trefoil.degree Trefoil.degree_surjective (.ofMul Trefoil.quotient) := by
  rw [← map_neg]
  exact congrArg (mk _ _) (Subtype.ext Trefoil.swap_quotient)

end Published.Alexander.Module.Sanity
