import Canon.RepresentationTheory.Homological.GroupCohomology.Derived
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Group
import Canon.Aliases.CategoryH

universe u

open CategoryTheory Limits

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- `G`-modules have enough injectives (Milne, Proposition 1.5), transported from
`k[G]`-modules along `Rep k G ≌ ModuleCat k[G]`; this supplies the injective resolutions
`derivedFunctor` is computed from. -/
instance enoughInjectivesRep : EnoughInjectives (Rep.{u} k G) :=
  EnoughInjectives.of_equivalence Rep.toModuleMonoidAlgebra

/-- `H^0(G,M) = M^G`: the zeroth cohomology functor is the invariants functor (invariants
are left exact, being a right adjoint).
Catalogue: nt-def-group-cohomology-h-r-g-m. -/
theorem derivedFunctor_zero_iso_invariants :
    Nonempty (derivedFunctor k G 0 ≅ Rep.invariantsFunctor k G) :=
  ⟨Functor.rightDerivedZeroIsoSelf _⟩

/-- Injective `G`-modules are acyclic: `H^{r+1}(G,I) = 0` for `I` injective in `Rep k G`.
Catalogue: nt-def-group-cohomology-h-r-g-m. -/
theorem isZero_derivedFunctor_succ_of_injective (I : Rep.{u} k G) [Injective I] (r : ℕ) :
    IsZero ((derivedFunctor k G (r + 1)).obj I) :=
  Functor.isZero_rightDerived_obj_injective_succ _ _ _

/-- The homogeneous cochains compute group cohomology: `H^n(CQ^•(G,A)) ≅ H^n(G,A)`, Mathlib's
group cohomology (defined by inhomogeneous cochains).
Catalogue: nt-def-homogeneous-cochain. -/
theorem homogeneousCochains_homology_iso (A : Rep.{u} k G) (n : ℕ) :
    Nonempty ((homogeneousCochains A).homology n ≅ groupCohomology A n) :=
  ⟨(groupCohomologyIso A n (Rep.standardResolution k G)).symm⟩

/-- The homogeneous coboundary in degree `0`: `(dφ)(g₀,g₁) = φ(g₁) - φ(g₀)`.
Catalogue: nt-def-homogeneous-cochain. -/
theorem homogeneousCochains_d_zero_apply (A : Rep.{u} k G)
    (φ : (Rep.standardComplex k G).X 0 ⟶ A) (x : Fin 2 → G) :
    (((homogeneousCochains A).d 0 1).hom φ).hom (MonoidAlgebra.single x 1) =
      φ.hom (MonoidAlgebra.single (fun _ => x 1) 1) -
        φ.hom (MonoidAlgebra.single (fun _ => x 0) 1) := by
  have key : ∀ (f f' : Fin 1 → G) (r : k), f = f' → r = 1 →
      φ.hom (MonoidAlgebra.single f r) = φ.hom (MonoidAlgebra.single f' 1) := by
    rintro f _ r rfl rfl; rfl
  have key' : ∀ (f f' : Fin 1 → G) (r : k), f = f' → r = -1 →
      φ.hom (MonoidAlgebra.single f r) = -φ.hom (MonoidAlgebra.single f' 1) := by
    rintro f _ r rfl rfl
    exact (congrArg φ.hom (MonoidAlgebra.single_neg f 1)).trans (map_neg φ.hom _)
  have hd := Rep.standardComplex.d_apply (k := k) (G := G) (n := 0) (MonoidAlgebra.single x 1)
  rw [Rep.standardComplex.d_of, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    add_zero] at hd
  change φ.hom (((Rep.standardComplex k G).d (0 + 1) 0).hom (MonoidAlgebra.single x 1)) = _
  refine (congrArg φ.hom hd).trans ?_
  rw [map_add, sub_eq_add_neg]
  exact congrArg₂ (· + ·)
    (key _ _ _ (by funext i; rw [Subsingleton.elim (α := Fin 1) i 0]; rfl) (by simp))
    (key' _ _ _ (by funext i; rw [Subsingleton.elim (α := Fin 1) i 0]; rfl) (by simp))

/-- Every crossed homomorphism `φ : G → M` has `φ(e) = 0`.
Catalogue: nt-def-crossed-homomorphism. -/
theorem isCocycle₁_map_one {M : Type*} [AddCommGroup M] [DistribMulAction G M] (φ : G → M)
    (hφ : IsCocycle₁ φ) : φ 1 = 0 := by
  simpa using hφ 1 1

end groupCohomology

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- The embedding `M → Ind^G(M₀)` sends `m` to the map `x ↦ x m`.
Catalogue: nt-con-canonical-acyclic-cover-of-a-g-module. -/
theorem toCoindBot_apply (M : Rep.{u} k G) (m : M) (x : G) :
    ((toCoindBot M).hom m).1 x = M.ρ x m :=
  rfl

/-- `0 → M → Ind^G(M₀) → M‾ → 0` is a short exact sequence of `G`-modules.
Catalogue: nt-con-canonical-acyclic-cover-of-a-g-module. -/
theorem coindBotShortComplex_shortExact (M : Rep.{u} k G) :
    (coindBotShortComplex M).ShortExact := by
  have hmono : Mono (toCoindBot M) := by
    rw [Rep.mono_iff_injective]
    intro a b h
    have h' : ((toCoindBot M).hom a).1 1 = ((toCoindBot M).hom b).1 1 := by rw [h]
    rw [toCoindBot_apply, toCoindBot_apply] at h'
    simpa using h'
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (toCoindBot M))) hmono
    (inferInstanceAs (Epi (cokernel.π (toCoindBot M))))

end Rep

namespace GroupExtension

variable {N E G : Type*} [CommGroup N] [Group E] [Group G] {S : GroupExtension N E G}

/-- The defining relation of the cocycle of a section: `s(σ) s(τ) = φ(σ,τ) · s(στ)`.
Catalogue: nt-def-group-extension. -/
theorem Section.inl_cocycle_mul (σ : S.Section) (g h : G) :
    S.inl (σ.cocycle (g, h)) * σ (g * h) = σ g * σ h := by
  simp [Section.cocycle, MonoidHom.apply_ofInjective_symm]

/-- Any preimage serves: for every `e` in `E`, conjugation by `e` on `N` is the automorphism
attached to the image of `e` in `G`. -/
theorem inducedConjAct_rightHom (e : E) : S.inducedConjAct (S.rightHom e) = S.conjAct e := by
  obtain ⟨m, hm⟩ : ∃ m : N, S.inl m = (S.surjInvRightHom (S.rightHom e))⁻¹ * e := by
    have hk : (S.surjInvRightHom (S.rightHom e))⁻¹ * e ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, S.surjInvRightHom.rightHom_section, inv_mul_cancel]
    rw [← S.range_inl_eq_ker_rightHom] at hk
    exact hk
  have he : e = S.surjInvRightHom (S.rightHom e) * S.inl m := by rw [hm, mul_inv_cancel_left]
  have h1 : S.conjAct (S.inl m) = 1 := by
    ext n
    apply S.inl_injective
    rw [S.inl_conjAct_comm, MulAut.one_apply, ← map_inv, ← map_mul, ← map_mul,
      mul_inv_cancel_comm]
  conv_rhs => rw [he, map_mul, h1, mul_one]
  rfl

/-- The induced action is conjugation by any lift: `S.inl (g · n) = s(g) n s(g)⁻¹` for every
section `s`.
Catalogue: nt-def-group-extension. -/
theorem inl_inducedConjAct (σ : S.Section) (g : G) (n : N) :
    S.inl (S.inducedConjAct g n) = σ g * S.inl n * (σ g)⁻¹ := by
  have h := inducedConjAct_rightHom (S := S) (σ g)
  rw [σ.rightHom_section] at h
  rw [h]
  exact S.inl_conjAct_comm

/-- The cocycle of a section satisfies the 2-cocycle identity for the induced action:
`φ(gh,j) φ(g,h) = (g · φ(h,j)) φ(g,hj)`.
Catalogue: nt-def-group-extension. -/
theorem Section.isMulCocycle₂_cocycle [SMul G N] (hsmul : ∀ (g : G) (n : N),
    g • n = S.inducedConjAct g n) (σ : S.Section) :
    groupCohomology.IsMulCocycle₂ σ.cocycle := by
  have hc : ∀ g h : G, S.inl (σ.cocycle (g, h)) = σ g * σ h * (σ (g * h))⁻¹ := fun g h =>
    eq_mul_inv_of_mul_eq (σ.inl_cocycle_mul g h)
  intro g h j
  apply S.inl_injective
  rw [mul_comm (σ.cocycle (g * h, j)), map_mul, map_mul, hsmul, inl_inducedConjAct σ, hc, hc, hc,
    hc, mul_assoc g h j]
  group

/-- A splitting (a section that is a homomorphism) has trivial cocycle.
Catalogue: nt-def-group-extension. -/
theorem Splitting.cocycle_eq_one (s : S.Splitting) : s.toSection.cocycle = 1 := by
  funext p
  apply S.inl_injective
  have h := s.toSection.inl_cocycle_mul p.1 p.2
  have hs : s.toSection (p.1 * p.2) = s.toSection p.1 * s.toSection p.2 := map_mul s.toMonoidHom _ _
  rw [hs, mul_eq_right] at h
  rw [h, Pi.one_apply, map_one]

end GroupExtension

namespace AliasAgreement.CategoryH
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: nt-con-bar-resolution. -/
theorem standardResolution_d_agreement {G : Type} [Group G] (n : ℕ) (c : Fin (n + 2) → G) :
    ((Rep.standardResolution ℤ G).complex.d (n + 1) n).hom
        (MonoidAlgebra.single c 1 : MonoidAlgebra ℤ (Fin (n + 2) → G)) =
      (∑ p : Fin (n + 2), MonoidAlgebra.single (c ∘ p.succAbove) ((-1 : ℤ) ^ p.val) :
        MonoidAlgebra ℤ (Fin (n + 1) → G)) := by
  first
  | exact Aliases.CategoryH.standardResolution_d_agreement
      (n := n)
      (c := c)
  | exact Aliases.CategoryH.standardResolution_d_agreement
      (n := n)
      (c := c) ..
  | (apply Aliases.CategoryH.standardResolution_d_agreement <;> assumption)

end AliasAgreement.CategoryH

/-- The differential `P₁ → P₀` of the standard resolution of `ℤ` over a group `H`, on a basis
tuple: `d₁(g₀,g₁) = (g₁) - (g₀)`, the deletion of `gᵢ` carrying the sign `(-1)ⁱ`.
Catalogue: nt-con-bar-resolution. -/
theorem Rep.standardResolution_d_one_zero_int {H : Type} [Group H] (g₀ g₁ : H) :
    ((Rep.standardResolution ℤ H).complex.d 1 0).hom
        (MonoidAlgebra.single ![g₀, g₁] 1 : MonoidAlgebra ℤ (Fin 2 → H)) =
      (MonoidAlgebra.single ![g₁] (1 : ℤ) - MonoidAlgebra.single ![g₀] (1 : ℤ) :
        MonoidAlgebra ℤ (Fin 1 → H)) := by
  have hd := Rep.standardComplex.d_apply (k := ℤ) (G := H) (n := 0)
    (MonoidAlgebra.single ![g₀, g₁] 1)
  rw [Rep.standardComplex.d_of] at hd
  refine hd.trans ?_
  have h0 : (![g₀, g₁] ∘ (0 : Fin 2).succAbove) = ![g₁] := by
    funext i; fin_cases i; rfl
  have h1 : (![g₀, g₁] ∘ (1 : Fin 2).succAbove) = ![g₀] := by
    funext i; fin_cases i; rfl
  rw [Fin.sum_univ_two, h0, h1, sub_eq_add_neg, ← MonoidAlgebra.single_neg]
  norm_num

/-- On the standard resolution of `ℤ` over a group `H`, `g` moves every entry of a basis tuple of
`P₁`, and then `d₁`: `d₁(g·(g₀,g₁)) = d₁(gg₀,gg₁) = (gg₁) - (gg₀)`.
Catalogue: nt-con-bar-resolution. -/
theorem Rep.standardResolution_d_one_zero_ρ_int {H : Type} [Group H] (g g₀ g₁ : H) :
    ((Rep.standardResolution ℤ H).complex.d 1 0).hom
        (((Rep.standardResolution ℤ H).complex.X 1).ρ g
          (MonoidAlgebra.single ![g₀, g₁] 1 : MonoidAlgebra ℤ (Fin 2 → H))) =
      (MonoidAlgebra.single ![g * g₁] (1 : ℤ) - MonoidAlgebra.single ![g * g₀] (1 : ℤ) :
        MonoidAlgebra ℤ (Fin 1 → H)) := by
  have hρ : ((Rep.standardResolution ℤ H).complex.X 1).ρ g
      (MonoidAlgebra.single ![g₀, g₁] 1 : MonoidAlgebra ℤ (Fin 2 → H)) =
        MonoidAlgebra.single ![g * g₀, g * g₁] 1 := by
    refine (Representation.ofMulAction_single g ![g₀, g₁] (1 : ℤ)).trans ?_
    congr 1
    funext i; fin_cases i <;> rfl
  rw [hρ]
  exact Rep.standardResolution_d_one_zero_int (g * g₀) (g * g₁)

/-- A crossed homomorphism that is not a homomorphism: for `ℤˣ = {±1}` acting on `ℤ` by
multiplication, `φ(u) = 1 - u` satisfies `φ(uv) = u • φ(v) + φ(u)`, while `φ(-1) = 2` and
`φ((-1)(-1)) = 0`.
Catalogue: nt-def-crossed-homomorphism. -/
theorem groupCohomology.isCocycle₁_units_int_one_sub :
    IsCocycle₁ (fun u : ℤˣ => (1 : ℤ) - (u : ℤ)) := by
  intro u v
  simp only [Units.val_mul, Units.smul_def, smul_eq_mul]
  ring

/-- Principal crossed homomorphisms: for a group `G` acting on an abelian group `M` and any
`a : M`, the map `g ↦ g • a - a` satisfies `φ(gh) = g • φ(h) + φ(g)`.
Catalogue: nt-def-crossed-homomorphism. -/
theorem groupCohomology.isCocycle₁_smul_sub {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (a : M) : IsCocycle₁ (fun g : G => g • a - a) := by
  intro g h
  simp only [mul_smul, smul_sub]
  abel

namespace GroupExtension

/-- Real example: for a semidirect product `N ⋊[φ] G` the attached action is `φ`. -/
theorem inducedConjAct_toGroupExtension {N G : Type*} [CommGroup N] [Group G] (φ : G →* MulAut N)
    (g : G) (n : N) : (SemidirectProduct.toGroupExtension φ).inducedConjAct g n = φ g n := by
  apply (SemidirectProduct.toGroupExtension φ).inl_injective
  rw [inl_inducedConjAct (SemidirectProduct.inr_splitting φ).toSection g n]
  change SemidirectProduct.inr g * SemidirectProduct.inl n * (SemidirectProduct.inr g)⁻¹ =
    SemidirectProduct.inl (φ g n)
  rw [← map_inv]
  exact (SemidirectProduct.inl_aut g n).symm

/-- The holomorph `ℤ ⋊ Aut(ℤ)` as an extension of `Aut(ℤ)` by `ℤ` (written multiplicatively). -/
abbrev holomorphInt : GroupExtension (Multiplicative ℤ)
    (Multiplicative ℤ ⋊[MonoidHom.id (MulAut (Multiplicative ℤ))] MulAut (Multiplicative ℤ))
    (MulAut (Multiplicative ℤ)) :=
  SemidirectProduct.toGroupExtension (MonoidHom.id (MulAut (Multiplicative ℤ)))

/-- Value: in the holomorph of `ℤ`, inversion acts on `ℤ` by `n ↦ -n`, so the attached action
is not trivial. -/
theorem inducedConjAct_holomorphInt_inv :
    holomorphInt.inducedConjAct (MulEquiv.inv (Multiplicative ℤ)) (Multiplicative.ofAdd 1) =
      Multiplicative.ofAdd (-1) := by
  rw [inducedConjAct_toGroupExtension]
  rfl

/-- The section `g ↦ (a, g)` of the holomorph of `ℤ`, with `a = 1 ∈ ℤ`; it is not a
homomorphism. -/
def shiftedSection : holomorphInt.Section where
  toFun g := ⟨Multiplicative.ofAdd 1, g⟩
  rightInverse_rightHom _ := rfl

theorem shiftedSection_apply (g : MulAut (Multiplicative ℤ)) :
    shiftedSection g = ⟨Multiplicative.ofAdd 1, g⟩ := rfl

/-- Value: the cocycle of the shifted section is `φ(σ,τ) = σ(a)`; for instance
`φ(inversion, 1) = a⁻¹`. This pins the order of the factors in `s(σ) s(τ) = φ(σ,τ) s(στ)`. -/
theorem cocycle_shiftedSection (g h : MulAut (Multiplicative ℤ)) :
    shiftedSection.cocycle (g, h) = g (Multiplicative.ofAdd 1) := by
  apply holomorphInt.inl_injective
  rw [eq_mul_inv_of_mul_eq (shiftedSection.inl_cocycle_mul g h)]
  simp only [shiftedSection_apply]
  change _ = (SemidirectProduct.inl (g (Multiplicative.ofAdd 1)) : Multiplicative ℤ ⋊[_] _)
  ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
      SemidirectProduct.left_inl, MonoidHom.id_apply]
    simp
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.right_inl]
    simp

variable {N E G : Type*} [CommGroup N] [Group E] [Group G] {S : GroupExtension N E G}

/-- Change of section: if `s'(σ) = c(σ) · s(σ)` with `c : G → N`, the two cocycles differ by the
coboundary of `c`: `φ'(σ,τ) = c(σ) · σc(τ) · c(στ)⁻¹ · φ(σ,τ)`. So the class in `H²` does not
depend on the section. -/
theorem Section.cocycle_eq_of_eq_inl_mul (σ σ' : S.Section) (c : G → N)
    (hc : ∀ g, σ' g = S.inl (c g) * σ g) (g h : G) :
    σ'.cocycle (g, h) =
      c g * S.inducedConjAct g (c h) * (c (g * h))⁻¹ * σ.cocycle (g, h) := by
  apply S.inl_injective
  have h1 : S.inl (σ.cocycle (g, h)) = σ g * σ h * (σ (g * h))⁻¹ :=
    eq_mul_inv_of_mul_eq (σ.inl_cocycle_mul g h)
  have h2 : S.inl (σ'.cocycle (g, h)) = σ' g * σ' h * (σ' (g * h))⁻¹ :=
    eq_mul_inv_of_mul_eq (σ'.inl_cocycle_mul g h)
  rw [h2, mul_right_comm (c g * _), S.inl.map_mul, S.inl.map_mul, S.inl.map_mul, S.inl.map_inv,
    inl_inducedConjAct σ, h1, hc g, hc h, hc (g * h)]
  group

end GroupExtension

namespace GroupExtension

/-- Rotation of the three coordinates of `ℤ³` (written multiplicatively),
`(a, b, c) ↦ (c, a, b)`: an automorphism of order three, so it differs from its inverse. -/
def rotate : MulAut (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) where
  toFun x := (x.2.2, x.1, x.2.1)
  invFun x := (x.2.1, x.2.2, x.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The holomorph `ℤ³ ⋊ Aut(ℤ³)` as an extension of `Aut(ℤ³)` by `ℤ³` (written
multiplicatively). -/
abbrev holomorphCube :
    GroupExtension (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ)
      ((Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) ⋊[MonoidHom.id
        (MulAut (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ))]
        MulAut (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ))
      (MulAut (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ)) :=
  SemidirectProduct.toGroupExtension
    (MonoidHom.id (MulAut (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ)))

/-- Value that tells the two sides of the conjugation apart: in the holomorph of `ℤ³` the
rotation `(a, b, c) ↦ (c, a, b)` acts on `ℤ³` as itself, `σ · n = s(σ) n s(σ)⁻¹`, and so sends
the first basis vector to the second one; conjugation on the other side, `s(σ)⁻¹ n s(σ)`, would
send it to the third. -/
theorem inducedConjAct_holomorphCube_rotate :
    holomorphCube.inducedConjAct rotate (Multiplicative.ofAdd 1, 1, 1) =
      (1, Multiplicative.ofAdd 1, 1) := by
  rw [inducedConjAct_toGroupExtension]
  rfl

variable {N E G : Type*} [CommGroup N] [Group E] [Group G] {S : GroupExtension N E G}

/-- The action is computed by any lift, not only by the values of a section: every preimage `e`
of `σ` satisfies `e · m = (σm) · e`. -/
theorem mul_inl_eq_inl_inducedConjAct_mul (e : E) (n : N) :
    e * S.inl n = S.inl (S.inducedConjAct (S.rightHom e) n) * e := by
  rw [inducedConjAct_rightHom, S.inl_conjAct_comm, inv_mul_cancel_right]

/-- The rule `(σ, m) ↦ σm` is an action of `G` on `N`: `(στ)m = σ(τm)`. -/
theorem inducedConjAct_mul_apply (g h : G) (n : N) :
    S.inducedConjAct (g * h) n = S.inducedConjAct g (S.inducedConjAct h n) := by
  have hgh := inducedConjAct_rightHom (S := S) (S.surjInvRightHom g * S.surjInvRightHom h)
  rw [map_mul, S.surjInvRightHom.rightHom_section, S.surjInvRightHom.rightHom_section] at hgh
  rw [hgh, map_mul]
  rfl

/-- The unit of `G` acts as the identity: `1m = m`. -/
theorem inducedConjAct_one_apply (n : N) : S.inducedConjAct 1 n = n := by
  have h1 := inducedConjAct_rightHom (S := S) 1
  rw [map_one, map_one] at h1
  rw [h1]
  rfl

/-- The attached action is trivial exactly when `N` is central in `E`. -/
theorem inducedConjAct_eq_one_iff_range_inl_le_center :
    (∀ g : G, S.inducedConjAct g = 1) ↔ S.inl.range ≤ Subgroup.center E := by
  constructor
  · rintro h _ ⟨n, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro e
    rw [mul_inl_eq_inl_inducedConjAct_mul, h]
    rfl
  · intro h g
    ext n
    apply S.inl_injective
    rw [inl_inducedConjAct S.surjInvRightHom, MulAut.one_apply,
      Subgroup.mem_center_iff.1 (h ⟨n, rfl⟩) (S.surjInvRightHom g), mul_inv_cancel_right]

end GroupExtension
