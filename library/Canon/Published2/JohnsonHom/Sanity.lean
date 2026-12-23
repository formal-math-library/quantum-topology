import Canon.HomologyCylinder.Surface
import Canon.Published2.JohnsonHom
import Canon.Surface.JohnsonHomomorphism

/-!
# Tests for the first Johnson homomorphism of a free group
-/

namespace Published2.JohnsonHom.Sanity

open scoped commutatorElement

/-- Example: inner automorphisms act trivially on the abelianization. -/
theorem conj_mem_IA {G : Type*} [Group G] (g : G) : MulAut.conj g ∈ IA G := fun x => by
  simp

/-- Non-example: the inversion of the integers is not an IA-automorphism. -/
theorem inv_notMem_IA : MulEquiv.inv (Multiplicative ℤ) ∉ IA (Multiplicative ℤ) := fun h => by
  have := congrArg (Abelianization.lift (MonoidHom.id (Multiplicative ℤ))) (h (.ofAdd 1))
  rw [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

variable {α : Type*}

/-- The abelianization of the free group on `α`, written additively. -/
abbrev H (α : Type*) := Additive (Abelianization (FreeGroup α))

/-- The class in the abelianization. -/
abbrev cls (x : FreeGroup α) : H α := .ofMul (Abelianization.of x)

/-- The map from the commutator subgroup to `Λ²H` is determined by its values at commutators. -/
theorem eq_commutatorClass {κ : commutator (FreeGroup α) →* Multiplicative (⋀[ℤ]^2 (H α))}
    (h : ∀ y z : FreeGroup α, κ ⟨⁅y, z⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ =
      .ofAdd (exteriorPower.ιMulti ℤ 2 ![cls y, cls z])) :
    κ = commutatorClass α := by
  have h' : commutator (FreeGroup α) ≤ (κ.eqLocus (commutatorClass α)).map (Subgroup.subtype _) :=
    Subgroup.commutator_le.2 fun y _ z _ =>
      ⟨_, (h y z).trans (commutatorClass_commutator y z).symm, rfl⟩
  ext c
  obtain ⟨c', hc, h⟩ := h' c.2
  exact Subtype.ext h ▸ congrArg (·.toAdd.1) hc

/-- The value at an inner automorphism: conjugation by `g` gives the map `[x] ↦ [g] ∧ [x]`. -/
theorem johnsonHom_conj (g x : FreeGroup α) :
    (johnsonHom α ⟨MulAut.conj g, conj_mem_IA g⟩).toAdd (cls x) =
      exteriorPower.ιMulti ℤ 2 ![cls g, cls x] :=
  congrArg Multiplicative.toAdd (commutatorClass_commutator g x)

/-- The values at the inner automorphisms are the maps `a ↦ h ∧ a` for `h` in `H`. -/
theorem mem_johnsonImage_conj (f : H α →ₗ[ℤ] ⋀[ℤ]^2 (H α)) :
    f ∈ johnsonImage (MulAut.conj : FreeGroup α →* _).range ↔
      ∃ h : H α, ∀ a, f a = exteriorPower.ιMulti ℤ 2 ![h, a] := by
  constructor
  · rintro ⟨⟨_, _⟩, ⟨g, rfl⟩, rfl⟩
    refine ⟨cls g, fun a => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    exact johnsonHom_conj g x
  · rintro ⟨h, hf⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective h
    refine ⟨⟨_, conj_mem_IA g⟩, ⟨g, rfl⟩, congrArg Multiplicative.ofAdd (LinearMap.ext fun a => ?_)⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    exact (johnsonHom_conj g x).trans (hf _).symm

/-- The class of a product of commutators. -/
theorem commutatorClass_prod {n : ℕ} (y z : Fin n → FreeGroup α)
    (h : (List.ofFn fun i => ⁅y i, z i⁆).prod ∈ commutator (FreeGroup α)) :
    (commutatorClass α ⟨_, h⟩).toAdd = ∑ i, exteriorPower.ιMulti ℤ 2 ![cls (y i), cls (z i)] := by
  let w (i : Fin n) : commutator (FreeGroup α) :=
    ⟨⁅y i, z i⁆, Subgroup.commutator_mem_commutator trivial trivial⟩
  have : (⟨_, h⟩ : commutator (FreeGroup α)) = (List.ofFn w).prod := Subtype.ext (by
    simp [List.map_ofFn, Function.comp_def, w])
  rw [this, map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg Multiplicative.toAdd (commutatorClass_commutator _ _)

/-- The class of an element of the third term `[F, [F, F]]` of the lower central series is zero. -/
theorem commutatorClass_eq_one {c : commutator (FreeGroup α)}
    (h : (c : FreeGroup α) ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 2) :
    commutatorClass α c = 1 := by
  have h' : (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 2 ≤
      (commutatorClass α).ker.map (Subgroup.subtype _) :=
    Subgroup.commutator_le.2 fun y hy z _ => by
      have hy : Abelianization.of y = 1 := by
        rwa [← MonoidHom.mem_ker, Abelianization.ker_of]
      refine ⟨_, (commutatorClass_commutator y z).trans ?_, rfl⟩
      rw [hy]
      exact congrArg Multiplicative.ofAdd (AlternatingMap.map_coord_zero _ 0 rfl)
  obtain ⟨c', hc, h⟩ := h' h
  exact Subtype.ext h ▸ hc

/-- Each element of the commutator subgroup is a product of commutators. -/
theorem exists_prod_eq {G : Type*} [Group G] {c : G} (hc : c ∈ commutator G) :
    ∃ (n : ℕ) (y z : Fin n → G), (List.ofFn fun i => ⁅y i, z i⁆).prod = c := by
  suffices ∃ l : List (G × G), (l.map fun p => ⁅p.1, p.2⁆).prod = c by
    obtain ⟨l, h⟩ := this
    exact ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2, by
      conv_rhs => rw [← h, ← List.ofFn_get l, List.map_ofFn]
      rfl⟩
  rw [commutator_eq_closure] at hc
  induction hc using Subgroup.closure_induction with
  | mem c h => obtain ⟨y, z, rfl⟩ := h; exact ⟨[(y, z)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l ++ m, by simp⟩
  | inv x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨(l.map Prod.swap).reverse, by simp [List.prod_inv_reverse, Function.comp_def]⟩

/-- The values of `cubeToHom Q t` are the contractions of `t` with the linear forms `Q(·, y)`. -/
theorem coe_cubeToHom {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : LinearMap.BilinForm R M) (t : ⋀[R]^3 M) (y : M) :
    (cubeToHom Q t y : ExteriorAlgebra R M) =
      CliffordAlgebra.contractLeft (Q.flip y) (t : ExteriorAlgebra R M) := by
  suffices (Submodule.subtype _).comp ((cubeToHom Q).flip y) =
      (CliffordAlgebra.contractLeft (Q.flip y)).comp (Submodule.subtype (⋀[R]^3 M)) from
    DFunLike.congr_fun this t
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  have h : ExteriorAlgebra.ι R (v 2) * ExteriorAlgebra.ι R (v 0) =
      -(ExteriorAlgebra.ι R (v 0) * ExteriorAlgebra.ι R (v 2)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  simp only [cubeToHom, LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Submodule.subtype_apply]
  simp [h, Matrix.vecTail, CliffordAlgebra.contractLeft_ι_mul, mul_sub, ← Algebra.commutes,
    ← Algebra.smul_def]
  abel

/-- **Agreement with the Johnson homomorphism of a surface**: an element `t` of `Λ³H` is its value
at an automorphism `φ` exactly when `t`, seen as a map from `H` to `Λ²H`, is `johnsonHom α φ`. -/
theorem isJohnsonValue_iff (Q : LinearMap.BilinForm ℤ (H α)) (φ : IA (FreeGroup α))
    (t : ⋀[ℤ]^3 (H α)) :
    Surface.IsJohnsonValue (fun x : FreeGroup α => cls x) Q (φ : MulAut (FreeGroup α)) t ↔
      (johnsonHom α φ).toAdd = cubeToHom Q t := by
  constructor
  · refine fun h => LinearMap.ext fun a => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨n, y, z, h1, h2⟩ := h x
    have hc : (List.ofFn fun i => ⁅y i, z i⁆).prod ∈ commutator (FreeGroup α) :=
      Subgroup.list_prod_mem _ fun c hc => by
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hc
        exact Subgroup.commutator_mem_commutator trivial trivial
    have h3 : commutatorClass α ⟨_, IA.mul_inv_mem φ x⟩ = commutatorClass α ⟨_, hc⟩ :=
      mul_inv_eq_one.1 ((map_mul_inv _ _ _).symm.trans (commutatorClass_eq_one h1))
    refine Subtype.ext (Eq.trans ?_ (h2.trans (coe_cubeToHom Q t _).symm))
    refine (congrArg (·.toAdd.1) (h3)).trans ?_
    rw [commutatorClass_prod]
    simp
  · intro h x
    obtain ⟨n, y, z, h1⟩ := exists_prod_eq (IA.mul_inv_mem φ x)
    refine ⟨n, y, z, ?_, ?_⟩
    · rw [h1, mul_inv_cancel]
      exact one_mem _
    · have hc := h1 ▸ IA.mul_inv_mem φ x
      have h2 : (johnsonHom α φ).toAdd (cls x) = (commutatorClass α ⟨_, hc⟩).toAdd :=
        congrArg (fun c => (commutatorClass α c).toAdd) (Subtype.ext h1.symm)
      rw [← coe_cubeToHom, ← h, h2, commutatorClass_prod]
      simp

/-- **Agreement with the Johnson homomorphisms of a surface with one boundary circle**: identify the
free group with the fundamental group `π` of the surface, let `σ` be the automorphism that `φ` gives
of the quotient of `π` by the third term of its lower central series, and let `τ` be the first
Johnson homomorphism of `σ`. If the value of `τ` at the class of `x` is represented by `c`, then the
value of `johnsonHom α φ` at the class of `x` is the class of `c`. -/
theorem johnsonHom_of_isJohnsonHom {g : ℕ} {S : Surface.OneBoundary g}
    (e : FreeGroup α ≃* FundamentalGroup S.carrier S.basepoint) (φ : IA (FreeGroup α)) {σ τ}
    (hσ : ∀ x, σ (QuotientGroup.mk (e x)) = QuotientGroup.mk (e ((φ : MulAut (FreeGroup α)) x)))
    (hτ : S.IsJohnsonHom 1 σ τ) (x : FreeGroup α) (c : commutator (FreeGroup α))
    (hc : (τ (S.homologyClass (e x))).toMul.1 = QuotientGroup.mk (e c)) :
    (johnsonHom α φ).toAdd (cls x) = (commutatorClass α c).toAdd := by
  have h := QuotientGroup.eq.1 ((hσ x).symm.trans ((hτ (e x)).trans (congrArg (· * _) hc)))
  have h₁ : (e ((φ : MulAut (FreeGroup α)) x))⁻¹ * (e c * e x) =
      e (((φ : MulAut (FreeGroup α)) x)⁻¹ * (c * x)) := by
    rw [map_mul, map_mul, map_inv]
  have h₂ : e.symm (e _) ∈ (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 2 :=
    Group.lowerCentralSeries_le_comap e.symm.toMonoidHom 2 (h₁ ▸ h)
  rw [e.symm_apply_apply] at h₂
  have h₃ : (((φ : MulAut (FreeGroup α)) x * x⁻¹)⁻¹ * c : FreeGroup α) ∈
      (⊤ : Subgroup (FreeGroup α)).lowerCentralSeries 2 := by
    simpa [mul_assoc] using (inferInstance : Subgroup.Normal _).conj_mem _ h₂ x
  have h₄ := commutatorClass_eq_one (c := ⟨_, IA.mul_inv_mem φ x⟩⁻¹ * c) h₃
  rw [map_mul, map_inv, inv_mul_eq_one] at h₄
  exact congrArg Multiplicative.toAdd h₄

/-- The automorphism of the free group on three letters that multiplies the first letter by the
commutator of the other two. -/
def transvection : MulAut (FreeGroup (Fin 3)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift ![.of 0 * ⁅FreeGroup.of (1 : Fin 3), FreeGroup.of 2⁆, .of 1, .of 2])
    (FreeGroup.lift ![.of 0 * ⁅FreeGroup.of (1 : Fin 3), FreeGroup.of 2⁆⁻¹, .of 1, .of 2])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [commutatorElement_def, mul_assoc])
    (FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [commutatorElement_def, mul_assoc])

theorem transvection_mem_IA : transvection ∈ IA (FreeGroup (Fin 3)) := by
  suffices Abelianization.of.comp transvection.toMonoidHom = Abelianization.of from
    fun x => DFunLike.congr_fun this x
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [transvection, commutatorElement_def]

/-- Example: the value at this automorphism sends `[x₀]` to `[x₁] ∧ [x₂]`. -/
theorem johnsonHom_transvection :
    (johnsonHom _ ⟨transvection, transvection_mem_IA⟩).toAdd (cls (.of 0)) =
      exteriorPower.ιMulti ℤ 2 ![cls (FreeGroup.of 1), cls (FreeGroup.of 2)] :=
  congrArg Multiplicative.toAdd <|
    (congrArg (commutatorClass (Fin 3)) (Subtype.ext (by simp [transvection]))).trans
      ((map_conj_eq commutatorClass_commutator _ (.of 0)).trans
        (commutatorClass_commutator (.of 1) (.of 2)))

end Published2.JohnsonHom.Sanity
