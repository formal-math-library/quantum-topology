import Canon.LinearAlgebra.TateVectorSpace.LagrangianTriple
import Canon.LinearAlgebra.TateVectorSpace.LagrangianTriple.Sanity
import Mathlib.LinearAlgebra.QuadraticForm.Prod

open Module QuadraticForm LagrangianTripleSanity

namespace RT.Witnesses.LinearAlgebra.TateVectorSpace.LagrangianTriple

/-- The sum of two non-degenerate quadratic forms is non-degenerate. -/
theorem nondegenerate_prod {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {Q₁ : QuadraticForm k V} {Q₂ : QuadraticForm k W}
    (h₁ : Q₁.polarBilin.Nondegenerate) (h₂ : Q₂.polarBilin.Nondegenerate) :
    (Q₁.prod Q₂).polarBilin.Nondegenerate := by
  refine ⟨fun x hx => Prod.ext (h₁.1 _ fun y => ?_) (h₂.1 _ fun y => ?_),
    fun x hx => Prod.ext (h₁.2 _ fun y => ?_) (h₂.2 _ fun y => ?_)⟩
  · simpa using hx (y, 0)
  · simpa using hx (0, y)
  · simpa using hx (y, 0)
  · simpa using hx (0, y)

/-- The product of two Lagrangians is Lagrangian in the orthogonal sum. -/
theorem isLagrangian_prod {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {Q₁ : QuadraticForm k V} {Q₂ : QuadraticForm k W}
    {L₁ : Submodule k V} {L₂ : Submodule k W} (h₁ : Q₁.IsLagrangian L₁)
    (h₂ : Q₂.IsLagrangian L₂) : QuadraticForm.IsLagrangian (Q₁.prod Q₂) (L₁.prod L₂) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [QuadraticMap.prod_apply, h₁.1 _ hx.1, h₂.1 _ hx.2, add_zero]
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_prod]
  constructor
  · intro h
    constructor
    · rw [← h₁.2, LinearMap.BilinForm.mem_orthogonal_iff]
      intro n hn
      simpa using h (n, 0) ⟨hn, L₂.zero_mem⟩
    · rw [← h₂.2, LinearMap.BilinForm.mem_orthogonal_iff]
      intro n hn
      simpa using h (0, n) ⟨L₁.zero_mem, hn⟩
  · rintro ⟨ha, hb⟩ n hn
    rw [← h₁.2, LinearMap.BilinForm.mem_orthogonal_iff] at ha
    rw [← h₂.2, LinearMap.BilinForm.mem_orthogonal_iff] at hb
    have h1 := ha n.1 hn.1
    have h2 := hb n.2 hn.2
    simp only [QuadraticMap.polarBilin_apply_apply] at h1 h2 ⊢
    simp [h1, h2]

/-- The doubled hyperbolic triple `(ℚ² ⊕ ℚ²; ℚ e ⊕ ℚ e, ℚ f ⊕ ℚ f)`. -/
noncomputable def Tdouble : LagrangianTriple ℚ ((ℚ × ℚ) × (ℚ × ℚ)) where
  form := hyp.prod hyp
  nondegenerate := nondegenerate_prod hyp_nondegenerate hyp_nondegenerate
  plus := Le.prod Le
  minus := Lf.prod Lf
  isLagrangian_plus := isLagrangian_prod isLagrangian_Le isLagrangian_Le
  isLagrangian_minus := isLagrangian_prod isLagrangian_Lf isLagrangian_Lf

/-- The isotropic line `Λ = 0 ⊕ ℚ e ⊆ L'₊`. -/
abbrev Lam : Submodule ℚ ((ℚ × ℚ) × (ℚ × ℚ)) := (⊥ : Submodule ℚ (ℚ × ℚ)).prod Le

/-- Membership in `Λ`. -/
theorem mem_Lam {x : (ℚ × ℚ) × (ℚ × ℚ)} : x ∈ Lam ↔ x.1 = 0 ∧ x.2.2 = 0 := by
  rw [Submodule.mem_prod, Submodule.mem_bot, mem_Le]

/-- `Λ^⊥ = ℚ² ⊕ ℚ e`. -/
theorem mem_perp_Lam {x : (ℚ × ℚ) × (ℚ × ℚ)} :
    x ∈ LinearMap.BilinForm.orthogonal Tdouble.form.polarBilin Lam ↔ x.2.2 = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have := h ((0, 0), (1, 0)) (mem_Lam.2 ⟨rfl, rfl⟩)
    simpa [Tdouble, hyp_polar] using this
  · intro hx n hn
    obtain ⟨h1, h2⟩ := mem_Lam.1 hn
    simp [Tdouble, hyp_polar, h1, h2, hx]

noncomputable def incl : ℚ × ℚ →ₗ[ℚ]
    ↥(LinearMap.BilinForm.orthogonal Tdouble.form.polarBilin Lam) where
  toFun x := ⟨(x, 0), mem_perp_Lam.2 rfl⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp)

/-- The map `ℚ² → Λ^⊥/Λ`, `x ↦ [(x, 0)]`. -/
noncomputable def toSub : ℚ × ℚ →ₗ[ℚ] Tdouble.SubquotientSpace Lam :=
  (Submodule.mkQ _).comp incl

/-- Every class of `Λ^⊥/Λ` is that of its first component. -/
theorem mkQ_eq_toSub (z : ↥(LinearMap.BilinForm.orthogonal Tdouble.form.polarBilin Lam)) :
    Submodule.mkQ _ z = toSub (z : (ℚ × ℚ) × (ℚ × ℚ)).1 := by
  show Submodule.Quotient.mk z = Submodule.Quotient.mk (incl _)
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  refine mem_Lam.2 ⟨?_, ?_⟩
  · simp [incl]
  · simpa [incl] using mem_perp_Lam.1 z.2

/-- `x ↦ [(x, 0)]` is bijective. -/
theorem toSub_bijective : Function.Bijective toSub := by
  refine ⟨fun x y h => ?_, fun q => ?_⟩
  · rw [toSub, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap] at h
    have := (mem_Lam.1 h).1
    simpa [incl, sub_eq_zero] using this
  · obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨_, (mkQ_eq_toSub z).symm⟩

/-- The isomorphism `ℚ² ≅ Λ^⊥/Λ`. -/
noncomputable def subEquiv : (ℚ × ℚ) ≃ₗ[ℚ] Tdouble.SubquotientSpace Lam :=
  LinearEquiv.ofBijective toSub toSub_bijective

/-- `subEquiv` carries `L` onto the image of `L ⊕ L'` in `Λ^⊥/Λ`. -/
theorem map_subEquiv (L L' : Submodule ℚ (ℚ × ℚ)) (hL : (0 : ℚ × ℚ) ∈ L') :
    L.map subEquiv.toLinearMap = Tdouble.subquotientOf Lam (L.prod L') := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Submodule.mem_map.2 ⟨incl x, ⟨hx, hL⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact Submodule.mem_map.2 ⟨_, hz.1, (mkQ_eq_toSub z).symm⟩

/-- A non-identity morphism of `𝒯`: the hyperbolic plane `(ℚ²; ℚ e, ℚ f)` as the subquotient of
the doubled hyperbolic triple at the line `Λ = 0 ⊕ ℚ e ≠ 0`.
See more: Beilinson–Drinfeld, Hitchin's integrable system, 4.2.11 (p. 140). -/
noncomputable def hyperbolicSubquotientHom : Ttr.SubquotientHom Tdouble where
  lattice := Lam
  le_plus := fun x hx => ⟨(Submodule.mem_bot ℚ).1 hx.1 ▸ Le.zero_mem, hx.2⟩
  inf_minus := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hm⟩
    obtain ⟨h1, h2⟩ := mem_Lam.1 hx
    have h3 := mem_Lf.1 hm.2
    rw [Submodule.mem_bot]
    exact Prod.ext h1 (Prod.ext h3 h2)
  equiv := subEquiv
  map_form x := by
    show hyp x + hyp 0 = hyp x
    simp
  map_plus := map_subEquiv Le Le Le.zero_mem
  map_minus := map_subEquiv Lf Lf Lf.zero_mem

/-- The lattice of `hyperbolicSubquotientHom` is non-zero. -/
theorem hyperbolicSubquotientHom_lattice_ne_bot : hyperbolicSubquotientHom.lattice ≠ ⊥ := by
  intro h
  have hm : (((0 : ℚ), (0 : ℚ)), ((1 : ℚ), (0 : ℚ))) ∈ hyperbolicSubquotientHom.lattice :=
    mem_Lam.2 ⟨rfl, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  simp at hm

end RT.Witnesses.LinearAlgebra.TateVectorSpace.LagrangianTriple
