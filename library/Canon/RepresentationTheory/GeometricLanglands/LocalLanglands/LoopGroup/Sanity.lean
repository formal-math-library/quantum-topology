import Canon.RepresentationTheory.GeometricLanglands.LocalLanglands.LoopGroup
import Canon.NumberTheory.Automorphic.Generic
import Mathlib.Algebra.Module.Lattice

noncomputable section

universe u

namespace Submodule.IsLattice

/-- The standard lattice `Λ₀ = O^n` (the image of `O^n → F^n`) is a lattice in `F^n`. -/
theorem standard {F : Type*} [Field F] (O : ValuationSubring F) (n : ℕ) :
    Submodule.IsLattice F (LinearMap.range (LinearMap.pi fun i : Fin n =>
      (Algebra.linearMap O F).comp (LinearMap.proj i) : (Fin n → O) →ₗ[O] (Fin n → F))) := by
  refine ⟨by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _, ?_⟩
  rw [eq_top_iff, ← (Pi.basisFun F (Fin n)).span_eq]
  refine Submodule.span_mono (Set.range_subset_iff.2 fun j => LinearMap.mem_range.2
    ⟨Pi.single j 1, funext fun i => ?_⟩)
  simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval, Algebra.linearMap_apply, Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp

end Submodule.IsLattice

namespace PowerSeries

variable (k : Type*) [Field k]

/-- Characterisation: the rescaling `t ↦ at` has linear coefficient `a`. -/
theorem autLinearCoeff_rescaleAut (a : kˣ) : autLinearCoeff k (rescaleAut k a) = a := by
  ext
  show coeff 1 (rescale (a : k) X) = a
  rw [rescale_X, coeff_C_mul, coeff_one_X, mul_one]

/-- Characterisation: `t ↦ at` is tangent to the identity iff `a = 1` (`k^× ∩ Aut⁺ O = 1`). -/
theorem rescaleAut_mem_autPlus_iff (a : kˣ) : rescaleAut k a ∈ autPlus k ↔ a = 1 := by
  rw [MonoidHom.mem_ker, autLinearCoeff_rescaleAut]

/-- Non-instance: `t ↦ -t` is not in `Aut⁺ O` over `ℚ`. -/
theorem rescaleAut_neg_one_not_mem_autPlus : rescaleAut ℚ (-1) ∉ autPlus ℚ := fun h => by
  have := congrArg Units.val (autLinearCoeff_rescaleAut ℚ (-1))
  rw [h] at this
  norm_num at this

/-- Characterisation: `Aut O = k^× ⋉ Aut⁺ O`, i.e. `(φ, a) ↦ φ ∘ (t ↦ at)` is bijective. -/
theorem autSemidirect_bijective : Function.Bijective (autSemidirect k) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun ⟨φ, a⟩ h => ?_, fun σ => ?_⟩
  · have h' : (φ : PowerSeries k ≃ₐ[k] PowerSeries k) * rescaleAut k a = 1 := h
    have ha : a = 1 := by
      have := congrArg (autLinearCoeff k) h'
      rwa [map_mul, φ.2, autLinearCoeff_rescaleAut, one_mul, map_one] at this
    subst ha
    rw [map_one, mul_one] at h'
    exact SemidirectProduct.ext (Subtype.ext h') rfl
  · refine ⟨⟨⟨σ * (rescaleAut k (autLinearCoeff k σ))⁻¹, ?_⟩, autLinearCoeff k σ⟩, ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, autLinearCoeff_rescaleAut, mul_inv_cancel]
    · exact inv_mul_cancel_right σ _

end PowerSeries

namespace AlgebraicGeometry.LoopGroup

/-- `Ẑ`, the profinite completion of `ℤ`. -/
local notation "Ẑ" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))

/-- Continuity: into `ℚ` with the discrete topology, every naive Langlands parameter is trivial
(the image of `Ẑ` is compact, hence finite, and `ℚ` is torsion-free). -/
theorem subsingleton_naiveLanglandsParameter_rat [TopologicalSpace (Multiplicative ℚ)]
    [DiscreteTopology (Multiplicative ℚ)] :
    Subsingleton (NaiveLanglandsParameter (Multiplicative ℚ)) := by
  have triv : ∀ (σ : ContinuousMonoidHom Ẑ (Multiplicative ℚ)) x, σ x = 1 := fun σ x => by
    by_contra hx
    have hfin := (isCompact_range σ.continuous).finite_of_discrete
    refine Set.infinite_of_injective_forall_mem (s := Set.range σ) (f := fun m : ℕ => σ x ^ m)
      (fun m m' h => ?_)
      (fun m => ⟨x ^ m, map_pow σ x m⟩) hfin
    have h' := congrArg Multiplicative.toAdd h
    simp only [toAdd_pow, nsmul_eq_mul] at h'
    have h0 : Multiplicative.toAdd (σ x) ≠ 0 := fun h0 => hx (by rw [← ofAdd_toAdd (σ x), h0,
      ofAdd_zero])
    exact_mod_cast mul_right_cancel₀ h0 h'
  refine ⟨fun p q => Quotient.inductionOn₂ p q fun σ τ => ?_⟩
  exact Quotient.sound (show (naiveLanglandsParameterSetoid (Multiplicative ℚ)).r σ τ from
    ⟨1, fun x => by rw [triv σ, triv τ, mul_one, one_mul, inv_one]⟩)

section Finite

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
  [IsTopologicalGroup G]

/-- The continuous homomorphism `Ẑ → G`, `1 ↦ g`, for `G` finite discrete. -/
def zHatHom (g : G) : ContinuousMonoidHom Ẑ G :=
  (ProfiniteGrp.ProfiniteCompletion.lift (P := ProfiniteGrp.of G)
    (GrpCat.ofHom (zpowersHom G g))).hom

/-- `zHatHom g` sends `n ∈ ℤ ⊆ Ẑ` to `g ^ n`. -/
theorem zHatHom_etaFn (g : G) (n : Multiplicative ℤ) :
    zHatHom g (ProfiniteGrp.ProfiniteCompletion.etaFn _ n) = g ^ n.toAdd :=
  congrArg (fun f => GrpCat.Hom.hom f n) (ProfiniteGrp.ProfiniteCompletion.lift_eta
    (P := ProfiniteGrp.of G) (GrpCat.ofHom (zpowersHom G g)))

end Finite

/-- Conjugacy: into `S₃` (discrete), the parameters `1 ↦ (0 1)` and `1 ↦ (1 2)` are equal,
though the homomorphisms differ. -/
theorem naiveLanglandsParameter_swap_eq [TopologicalSpace (Equiv.Perm (Fin 3))]
    [DiscreteTopology (Equiv.Perm (Fin 3))] [IsTopologicalGroup (Equiv.Perm (Fin 3))] :
    (Quotient.mk _ (zHatHom (Equiv.swap 0 1)) : NaiveLanglandsParameter (Equiv.Perm (Fin 3))) =
      Quotient.mk _ (zHatHom (Equiv.swap 1 2)) := by
  refine Quotient.sound ⟨Equiv.swap 0 2, fun x => congrFun (Continuous.ext_on
    (ProfiniteGrp.ProfiniteCompletion.denseRange _) (zHatHom (Equiv.swap 1 2)).continuous
    ((continuous_const.mul (zHatHom (Equiv.swap 0 1)).continuous).mul continuous_const)
    ?_) x⟩
  rintro _ ⟨n, rfl⟩
  have hc : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 0 2 * Equiv.swap 0 1 * (Equiv.swap 0 2)⁻¹ := by decide
  show zHatHom (Equiv.swap (1 : Fin 3) 2) (ProfiniteGrp.ProfiniteCompletion.etaFn _ n) =
    Equiv.swap (0 : Fin 3) 2 * zHatHom (Equiv.swap (0 : Fin 3) 1)
      (ProfiniteGrp.ProfiniteCompletion.etaFn _ n) * (Equiv.swap (0 : Fin 3) 2)⁻¹
  rw [zHatHom_etaFn, zHatHom_etaFn, hc, conj_zpow]

end AlgebraicGeometry.LoopGroup

namespace Matrix.GeneralLinearGroup

/-- The additive character `ψ = id : ℚ → ℚ` (multiplicatively). -/
def idChar : AddChar ℚ (Multiplicative ℚ) where
  toFun := Multiplicative.ofAdd
  map_zero_eq_one' := rfl
  map_add_eq_mul' _ _ := rfl

/-- `[[1, a, b], [0, 1, c], [0, 0, 1]] ∈ GL_3(ℚ)`. -/
def unipotent3 (a b c : ℚ) : GL (Fin 3) ℚ :=
  ⟨!![1, a, b; 0, 1, c; 0, 0, 1], !![1, -a, a * c - b; 0, 1, -c; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]; ring⟩

/-- `[[1, a, b], [0, 1, c], [0, 0, 1]] ∈ N(ℚ)`. -/
theorem unipotent3_mem (a b c : ℚ) : unipotent3 a b c ∈ unitriangularGroup 3 ℚ := by
  refine ⟨⟨fun i j h => ?_, fun i => ?_⟩, ⟨fun i j h => ?_, fun i => ?_⟩⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> simp_all [unipotent3]

/-- Test (computation): `Ψ_x([[1, a, b], [0, 1, c], [0, 0, 1]]) = ψ(a + c)` (`res = id`,
`ψ = id`): the superdiagonal entries are summed, the corner `b` is not. -/
theorem localWhittakerChar_unipotent3 (a b c : ℚ) :
    localWhittakerChar idChar (AddMonoidHom.id ℚ) ⟨unipotent3 a b c, unipotent3_mem a b c⟩ =
      Multiplicative.ofAdd (a + c) := by
  simp [localWhittakerChar, superdiagHom, Fin.sum_univ_two, unipotent3, idChar]

/-- Degenerate: for `GL_1` (`N` trivial) the Whittaker character is trivial. -/
theorem localWhittakerChar_gl_one {R k M : Type*} [CommRing R] [AddCommGroup k] [CommMonoid M]
    (ψ : AddChar k M) (res : R →+ k) (v : unitriangularGroup 1 R) :
    localWhittakerChar ψ res v = 1 := by
  simp [localWhittakerChar, superdiagHom]

variable {n : ℕ} {k : Type*} [AddCommGroup k] {M : Type*} [CommMonoid M]

/-- `Ψ(u) = 1` for `u ∈ N(O)`. -/
theorem adelicWhittakerChar_eq_one_of_integral {P : Type u} {Kₓ : P → Type u}
    [∀ x, Field (Kₓ x)] (Oₓ : ∀ x, ValuationSubring (Kₓ x)) (ψ : AddChar k M)
    (res : ∀ x, Kₓ x →+ k) (hres : ∀ x, ∀ a ∈ Oₓ x, res x a = 0)
    (v : adelicUnitriangular Oₓ n) (hv : ∀ x, v.1.1 x ∈ integral (Oₓ x) (n + 1)) :
    adelicWhittakerChar Oₓ ψ res hres v = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun x => ?_
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 (hv x)
  simp only [localWhittakerChar, superdiagHom, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd, AddChar.toMonoidHom_apply]
  rw [hres x _ (sum_mem fun i _ => by
    rw [← hg, GeneralLinearGroup.map_apply]; exact (g i.castSucc i.succ).2),
    AddChar.map_zero_eq_one]

/-- Characterisation (one place): with a single place `x`, `Ψ((u_x)) = Ψ_x(u_x)`. -/
theorem adelicWhittakerChar_unique {K : Type u} [Field K] (O : ValuationSubring K)
    (ψ : AddChar k M) (res : K →+ k) (hres : ∀ a ∈ O, res a = 0)
    (v : adelicUnitriangular (fun _ : PUnit.{u + 1} => O) n) :
    adelicWhittakerChar (fun _ => O) ψ (fun _ => res) (fun _ => hres) v =
      localWhittakerChar ψ res ⟨v.1.1 default, v.2 default trivial⟩ := by
  simp only [adelicWhittakerChar, MonoidHom.coe_mk, OneHom.coe_mk, finprod_unique]

/-- Test (`Ψ = 1` on `N(F)`, hypothesis form): for a field `F` with ring maps `ι_x : F → K_x`
whose residue-traces satisfy reciprocity `Σ_x res_x(ι_x f) = 0` (the residue theorem, a
hypothesis on the supplied `res_x`), `Ψ` is trivial on the diagonal image of `u ∈ N(F)`. -/
theorem adelicWhittakerChar_eq_one_of_rational {P : Type u} {Kₓ : P → Type u}
    [∀ x, Field (Kₓ x)] (Oₓ : ∀ x, ValuationSubring (Kₓ x)) (ψ : AddChar k M)
    (res : ∀ x, Kₓ x →+ k) (hres : ∀ x, ∀ a ∈ Oₓ x, res x a = 0)
    (F : Type u) [Field F] (ι : ∀ x, F →+* Kₓ x)
    (hrecip : ∀ f : F, ∑ᶠ x, res x (ι x f) = 0)
    (u : unitriangularGroup (n + 1) F) (v : adelicUnitriangular Oₓ n)
    (hv : ∀ x, v.1.1 x = GeneralLinearGroup.map (ι x) (u : GL (Fin (n + 1)) F)) :
    adelicWhittakerChar Oₓ ψ res hres v = 1 := by
  have hS : {x | v.1.1 x ∉ integral (Oₓ x) (n + 1)}.Finite := Filter.eventually_cofinite.1 v.1.2
  have hent : ∀ x ∉ hS.toFinset, ∀ i : Fin n,
      res x (ι x ((u : GL (Fin (n + 1)) F) i.castSucc i.succ)) = 0 := fun x hx i => by
    have hx' : v.1.1 x ∈ integral (Oₓ x) (n + 1) := by_contra fun h => hx (hS.mem_toFinset.2 h)
    obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hx'
    refine hres x _ ?_
    rw [← GeneralLinearGroup.map_apply, ← hv, ← hg, GeneralLinearGroup.map_apply]
    exact (g i.castSucc i.succ).2
  have hloc : ∀ x, localWhittakerChar ψ (res x) ⟨v.1.1 x, v.2 x trivial⟩ =
      ψ (∑ i : Fin n, res x (ι x ((u : GL (Fin (n + 1)) F) i.castSucc i.succ))) := fun x => by
    simp only [localWhittakerChar, superdiagHom, MonoidHom.coe_comp, Function.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidHom.toMultiplicative_apply_apply,
      toAdd_ofAdd, AddChar.toMonoidHom_apply, map_sum, hv, GeneralLinearGroup.map_apply]
  have hψ : ∀ (s : Finset P) (a : P → k), ∏ x ∈ s, ψ (a x) = ψ (∑ x ∈ s, a x) := fun s a => by
    induction s using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, AddChar.map_zero_eq_one]
    | cons x s hx ih => rw [Finset.prod_cons, Finset.sum_cons, ih, AddChar.map_add_eq_mul]
  simp only [adelicWhittakerChar, MonoidHom.coe_mk, OneHom.coe_mk, hloc]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hS.toFinset) fun x hx => by
      by_contra h
      exact hx (by simp only [hent x h, Finset.sum_const_zero, AddChar.map_zero_eq_one]),
    hψ, Finset.sum_comm, Finset.sum_eq_zero fun i _ => ?_, AddChar.map_zero_eq_one]
  rw [← finsum_eq_sum_of_support_subset _ fun x hx => by_contra fun h => hx (hent x h i)]
  exact hrecip _

/-- Agreement: for a field `F`, `N = unitriangularGroup` is the library's `upperUnitriangular`. -/
theorem unitriangularGroup_eq_upperUnitriangular (m : ℕ) (F : Type u) [Field F] :
    unitriangularGroup m F = upperUnitriangular m F := by
  ext g
  exact ⟨fun h => h.1, fun h => ⟨h, upperUnitriangular m F |>.inv_mem h⟩⟩

/-- Agreement: for `res = id`, `Ψ_x` is the library's `whittakerChar` (`Ωˣ` coerced to `Ω`). -/
theorem localWhittakerChar_eq_whittakerChar {F : Type u} [Field F] {Ω : Type*} [Field Ω]
    (ψ₀ : AddChar F Ω) (u : unitriangularGroup (n + 1) F) :
    localWhittakerChar ψ₀ (AddMonoidHom.id F) u = (whittakerChar ψ₀
      ⟨u.1, by rw [← unitriangularGroup_eq_upperUnitriangular]; exact u.2⟩ : Ω) := by
  rfl

end Matrix.GeneralLinearGroup
