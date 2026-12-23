import Canon.RepresentationTheory.Hecke.Ocneanu
import Canon.RepresentationTheory.Hecke.Bernstein
import Canon.RepresentationTheory.Hecke.Parameters.Sanity

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Along a reduced word, `h_{s₁} ⋯ h_{s_k} δ_e = δ_{s₁ ⋯ s_k}`.
Catalogue: rt-not-normalized-basis-element-t-x-sanity-helper. -/
theorem prod_heckeGenerator_apply_single_one {ω : List B} (hω : cs.IsReduced ω) :
    ((ω.map cs.heckeGenerator).prod : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
      (Finsupp.single 1 1) = Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have hnd : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      have h1 := hω.eq
      rw [wordProd_cons, List.length_cons, ← hω'.eq] at h1
      exact cs.not_isLeftDescent_iff.mpr h1
    rw [List.map_cons, List.prod_cons, Subalgebra.coe_mul, Module.End.mul_apply, ih hω']
    simp [heckeGenerator, heckeOperator, hnd, wordProd_cons]

/-- `T̃_e = T_e = 1`.
Catalogue: rt-not-normalized-basis-element-t-x-sanity-1. -/
theorem normalizedStandardBasis_one : cs.normalizedStandardBasis 1 = 1 := by
  obtain ⟨hred, hprod⟩ := (cs.exists_isReduced (1 : W)).choose_spec
  have hnil : (cs.exists_isReduced (1 : W)).choose = [] :=
    List.eq_nil_of_length_eq_zero (by rw [← hred.eq, ← hprod, length_one])
  simp [normalizedStandardBasis, hnil]

/-- Normalisation: `T̃_s = v T_s` is the library's generator `h_s`, not `v^{±1} h_s`.
Catalogue: rt-not-normalized-basis-element-t-x-sanity-2. -/
theorem normalizedStandardBasis_simple (i : B) :
    cs.normalizedStandardBasis (cs.simple i) = cs.heckeGenerator i := by
  obtain ⟨hred, hprod⟩ := (cs.exists_isReduced (cs.simple i)).choose_spec
  have hlen : (cs.exists_isReduced (cs.simple i)).choose.length = 1 := by
    rw [← hred.eq, ← hprod, length_simple]
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
  have hs : cs.simple j = cs.simple i := by rw [hprod, hj, wordProd_cons, wordProd_nil, mul_one]
  rw [normalizedStandardBasis, hj, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  refine Subtype.ext ?_
  change cs.heckeOperator j = cs.heckeOperator i
  unfold heckeOperator IsLeftDescent
  rw [hs]

/-- `T̃_x` is the standard basis element: `T̃_x δ_e = δ_x` in the regular module.
Catalogue: rt-not-normalized-basis-element-t-x-sanity-3. -/
theorem normalizedStandardBasis_apply_single_one (x : W) :
    (cs.normalizedStandardBasis x : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single x 1 := by
  obtain ⟨hred, hprod⟩ := (cs.exists_isReduced x).choose_spec
  rw [normalizedStandardBasis, cs.prod_heckeGenerator_apply_single_one hred, ← hprod]

/-- Agreement with `Hecke.Bernstein`: the unit `h_x` of `heckeStandardUnit` (the product of the
`h_s` along the same chosen reduced word) coerces to `T̃_x`.
Catalogue: rt-not-normalized-basis-element-t-x-sanity-4. -/
theorem heckeStandardUnit_val_eq (x : W) :
    ((cs.heckeStandardUnit x : cs.heckeAlgebraˣ) : cs.heckeAlgebra) =
      cs.normalizedStandardBasis x := by
  rw [CoxeterSystem.heckeStandardUnit, CoxeterSystem.normalizedStandardBasis,
    ← Units.coeHom_apply, map_list_prod, List.map_map]
  rfl

/-- The functional `δ_w ↦ v^{-ℓ(w)}` on `A[W]`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
def indexFunctional : (W →₀ ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  Finsupp.linearCombination ℤ[T;T⁻¹] fun w ↦ T (-(cs.length w : ℤ))

/-- `h_s` acts on the index functional by `v⁻¹`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem indexFunctional_comp_heckeOperator (i : B) :
    cs.indexFunctional ∘ₗ cs.heckeOperator i = (T (-1) : ℤ[T;T⁻¹]) • cs.indexFunctional := by
  have hT : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  refine Finsupp.lhom_ext fun w r ↦ ?_
  by_cases h : cs.IsLeftDescent w i
  · have hw : (cs.length w : ℤ) = cs.length (cs.simple i * w) + 1 := by
      have := cs.isLeftDescent_iff.mp h
      omega
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, indexFunctional, heckeOperator,
      Finsupp.linearCombination_single, h, ↓reduceIte, map_smul, map_add, smul_eq_mul, one_mul]
    rw [hw, neg_add, T_add]
    linear_combination (-(r * T (-(cs.length (cs.simple i * w) : ℤ)))) * hT
  · have hw : (cs.length (cs.simple i * w) : ℤ) = cs.length w + 1 := by
      have := cs.not_isLeftDescent_iff.mp h
      omega
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, indexFunctional, heckeOperator,
      Finsupp.linearCombination_single, h, ↓reduceIte, map_smul, smul_eq_mul, one_mul]
    rw [hw, neg_add, T_add]
    ring

/-- Every element of `H` acts on the index functional by a scalar.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem exists_indexFunctional_comp (φ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
    (hφ : φ ∈ cs.heckeAlgebra) :
    ∃ c : ℤ[T;T⁻¹], cs.indexFunctional ∘ₗ φ = c • cs.indexFunctional := by
  induction hφ using Algebra.adjoin_induction with
  | mem φ hφ =>
    obtain ⟨i, rfl⟩ := hφ
    exact ⟨T (-1), cs.indexFunctional_comp_heckeOperator i⟩
  | algebraMap r => exact ⟨r, LinearMap.ext fun u ↦ by simp⟩
  | add φ ψ _ _ h₁ h₂ =>
    obtain ⟨c₁, h₁⟩ := h₁
    obtain ⟨c₂, h₂⟩ := h₂
    exact ⟨c₁ + c₂, by rw [LinearMap.comp_add, h₁, h₂, add_smul]⟩
  | mul φ ψ _ _ h₁ h₂ =>
    obtain ⟨c₁, h₁⟩ := h₁
    obtain ⟨c₂, h₂⟩ := h₂
    refine ⟨c₁ * c₂, LinearMap.ext fun u ↦ ?_⟩
    have e₁ := LinearMap.congr_fun h₁ (ψ u)
    have e₂ := LinearMap.congr_fun h₂ u
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e₁ e₂ ⊢
    rw [Module.End.mul_apply, e₁, e₂, smul_smul]

/-- The index character `h ↦ f(h δ_e)`, `h_x ↦ v^{-ℓ(x)}` (`h_s ↦ v⁻¹`).
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
def indexChar : cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  cs.indexFunctional ∘ₗ LinearMap.applyₗ (Finsupp.single 1 1) ∘ₗ cs.heckeAlgebra.val.toLinearMap

/-- Unfolding `indexChar`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem indexChar_apply (h : cs.heckeAlgebra) :
    cs.indexChar h =
      cs.indexFunctional ((h : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)) :=
  rfl

/-- The index character is multiplicative.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem indexChar_mul (a b : cs.heckeAlgebra) :
    cs.indexChar (a * b) = cs.indexChar a * cs.indexChar b := by
  obtain ⟨c, hc⟩ := cs.exists_indexFunctional_comp a a.2
  have h1 : cs.indexFunctional (Finsupp.single 1 1) = 1 := by simp [indexFunctional]
  have ha : cs.indexChar a = c := by
    have := LinearMap.congr_fun hc (Finsupp.single 1 1)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, h1, smul_eq_mul, mul_one] at this
    rw [indexChar_apply, this]
  have := LinearMap.congr_fun hc ((b : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [ha, indexChar_apply, indexChar_apply, Subalgebra.coe_mul, Module.End.mul_apply, this]

/-- `h_s ↦ v⁻¹` under the index character.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem indexChar_heckeGenerator (i : B) : cs.indexChar (cs.heckeGenerator i) = T (-1) := by
  have := LinearMap.congr_fun (cs.indexFunctional_comp_heckeOperator i) (Finsupp.single 1 1)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this
  rw [indexChar_apply]
  change cs.indexFunctional (cs.heckeOperator i (Finsupp.single 1 1)) = _
  rw [this]
  simp [indexFunctional]

/-- The library's quadratic relation `h_s² = 1 + (v⁻¹ − v) h_s`, read off `h_s⁻¹`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem heckeGenerator_mul_self (i : B) :
    cs.heckeGenerator i * cs.heckeGenerator i =
      1 + (T (-1) - T 1 : ℤ[T;T⁻¹]) • cs.heckeGenerator i := by
  have key : cs.heckeGenerator i *
      (cs.heckeGenerator i + algebraMap ℤ[T;T⁻¹] _ (T 1 - T (-1))) = 1 :=
    (cs.heckeUnit i).mul_inv
  rw [mul_add, ← Algebra.commutes, ← Algebra.smul_def] at key
  rw [← key, add_assoc, ← add_smul, sub_add_sub_cancel, sub_self, zero_smul, add_zero]

/-- Dictionary with Birman–Brendle's relation (16): `x_i = v⁻¹ h_{s_i}` satisfies
`x_i² = (t − 1) x_i + t` with `t = v⁻²`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem smul_heckeGenerator_mul_self (i : B) :
    ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) * ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) =
      (T (-2) - 1 : ℤ[T;T⁻¹]) • ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) +
        algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T (-2)) := by
  have h1 : (T (-1) * T (-1) : ℤ[T;T⁻¹]) = T (-2) := by rw [← T_add]; norm_num
  have h2 : (T (-2) * (T (-1) - T 1) : ℤ[T;T⁻¹]) = (T (-2) - 1) * T (-1) := by
    rw [mul_sub, sub_mul, ← T_add, ← T_add, one_mul]; norm_num
  rw [smul_mul_smul_comm, heckeGenerator_mul_self, h1, smul_add, smul_smul, h2,
    Algebra.algebraMap_eq_smul_one, smul_smul, add_comm]

/-- Dictionary with relation (16), the braid relations: `x_i = v⁻¹ h_{s_i}` commute exactly when
the `h_{s_i}` do.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem smul_heckeGenerator_commute_iff (i j : B) :
    ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) * ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator j) =
        ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator j) * ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) ↔
      cs.heckeGenerator i * cs.heckeGenerator j = cs.heckeGenerator j * cs.heckeGenerator i := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm,
    ((isUnit_T (-1)).mul (isUnit_T (-1))).smul_left_cancel]

/-- Dictionary with relation (16), the braid relations: `x_i x_j x_i = x_j x_i x_j` for
`x_i = v⁻¹ h_{s_i}` exactly when it holds for the `h_{s_i}`.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem smul_heckeGenerator_braid_iff (i j : B) :
    ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) * ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator j) *
          ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) =
        ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator j) *
          ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) *
            ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator j) ↔
      cs.heckeGenerator i * cs.heckeGenerator j * cs.heckeGenerator i =
        cs.heckeGenerator j * cs.heckeGenerator i * cs.heckeGenerator j := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    (((isUnit_T (-1)).mul (isUnit_T (-1))).mul (isUnit_T (-1))).smul_left_cancel]

/-- The printed `H_{n+1}(t) = ⟨x_i | i < n⟩`, `x_i = v⁻¹ h_{s_i}` (indices from 0: the printed
`x_{i+1}`), is the library's `H_n = ⟨h_{s_i} | i < n⟩`: `v⁻¹` is a unit.
Catalogue: rt-def-ocneanu-trace-sanity-helper. -/
theorem adjoin_smul_heckeGenerator_eq (S : Set B) :
    Algebra.adjoin ℤ[T;T⁻¹]
        ((fun i ↦ (T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) '' S) =
      Algebra.adjoin ℤ[T;T⁻¹] (cs.heckeGenerator '' S) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, hi, rfl⟩
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem _ hi)) _
  · rintro _ ⟨i, hi, rfl⟩
    have e : cs.heckeGenerator i =
        (T 1 : ℤ[T;T⁻¹]) • ((T (-1) : ℤ[T;T⁻¹]) • cs.heckeGenerator i) := by
      rw [smul_smul, ← T_add]; norm_num
    rw [SetLike.mem_coe, e]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem _ hi)) _

end CoxeterSystem

namespace DiscreteEquivariantBundle.OrbitSanity

open ParabolicHeckeDatum

/-- The cyclic group of order 3.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-helper. -/
abbrev G₃ := Multiplicative (ZMod 3)

/-- The regular permutation bundle of `ℤ/3`, fibres `ℚ`.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-helper. -/
def bundle : DiscreteEquivariantBundle ℚ G₃ (fun _ : G₃ ↦ ℚ) :=
  (regularDatum G₃).toDiscreteEquivariantBundle

/-- The generator `g = 1 ∈ ℤ/3`.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-helper. -/
def g : G₃ := Multiplicative.ofAdd 1

/-- The shift `δ_x ↦ δ_{gx}`, in `H` since `ℤ/3` is abelian.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-helper. -/
def shift : bundle.heckeAlgebra :=
  ⟨regularRep G₃ g, (Subalgebra.mem_centralizer_iff ℚ).mpr <| by
    rintro _ ⟨h, rfl⟩
    change regularRep G₃ h * regularRep G₃ g = regularRep G₃ g * regularRep G₃ h
    rw [← map_mul, ← map_mul, mul_comm]⟩

/-- The identity lies in the component of the diagonal orbit.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-1. -/
theorem one_mem_orbitComponent_diagonal :
    (1 : bundle.heckeAlgebra) ∈ bundle.orbitComponent (Quotient.mk'' (1, 1)) := by
  intro x x' h
  have hne : x' ≠ x := fun he ↦ h (by
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
    exact ⟨x, by simp [he]⟩)
  refine LinearMap.ext fun v ↦ ?_
  simp [DFinsupp.single_eq_of_ne hne]

/-- The shift `E_x → E_{gx}` lies in `H_C` for the orbit `C` of `(g, 1)` (target, source).
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-2. -/
theorem shift_mem_orbitComponent : shift ∈ bundle.orbitComponent (Quotient.mk'' (g, 1)) := by
  intro x x' h
  have hne : x' ≠ g * x := fun he ↦ h (by
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
    exact ⟨x, by simp [he, mul_comm]⟩)
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lapply_apply,
    LinearMap.zero_apply]
  change regularRep G₃ g (DFinsupp.single x v) x' = 0
  rw [regularRep_single, DFinsupp.single_eq_of_ne hne]

/-- Non-instance: the shift does not lie in `H_C` for the orbit of `(1, g)` (order of the pair).
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-3. -/
theorem shift_not_mem_orbitComponent_swap :
    shift ∉ bundle.orbitComponent (Quotient.mk'' (1, g)) := by
  intro h
  have hC : ((g, 1) : G₃ × G₃) ∉ MulAction.orbitRel.Quotient.orbit
      (Quotient.mk'' ((1 : G₃), g) : MulAction.orbitRel.Quotient G₃ (G₃ × G₃)) := by
    rw [MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
    rintro ⟨a, ha⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one] at ha
    obtain ⟨h1, h2⟩ := ha
    rw [h1] at h2
    exact absurd h2 (by decide)
  have h0 := LinearMap.congr_fun (h 1 g hC) 1
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply, DFinsupp.lapply_apply,
    LinearMap.zero_apply] at h0
  change regularRep G₃ g (DFinsupp.single 1 1) g = 0 at h0
  rw [regularRep_single, mul_one, DFinsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- Every orbit on `X × X` for a finite `X` is finitary.
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-4. -/
theorem isFinitary_of_finite {Γ X : Type*} [Group Γ] [MulAction Γ X] [Finite X]
    (C : MulAction.orbitRel.Quotient Γ (X × X)) : C.IsFinitary :=
  fun _ ↦ Set.toFinite _

/-- Non-instance: the off-diagonal orbit of `Perm ℕ` on `ℕ × ℕ` is not finitary (its fibre over
`0` is `{n | n ≠ 0}`).
Catalogue: rt-def-orbit-component-hecke-algebra-finitary-orbit-sanity-5. -/
theorem not_isFinitary_perm :
    ¬MulAction.orbitRel.Quotient.IsFinitary
      (Quotient.mk'' ((1 : ℕ), (0 : ℕ)) : MulAction.orbitRel.Quotient (Equiv.Perm ℕ) (ℕ × ℕ)) := by
  intro h
  refine Set.Ioi_infinite (0 : ℕ) ((h 0).subset fun n hn ↦ ?_)
  rw [Set.mem_ofPred_eq, MulAction.orbitRel.Quotient.orbit_mk, MulAction.mem_orbit_iff]
  exact ⟨Equiv.swap 1 n, by
    simp [Equiv.Perm.smul_def, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : ℕ) ≠ 1)
      (Set.mem_Ioi.mp hn).ne]⟩

end DiscreteEquivariantBundle.OrbitSanity
