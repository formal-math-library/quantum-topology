import Canon.RepresentationTheory.GeometricLanglands.Relative.DualGroup

noncomputable section

universe u

open CategoryTheory

namespace LanglandsDual

variable {E : Type u} [CommRing E] {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}

open scoped Classical in
/-- The action of `Gal(ℂ/ℝ) = ℤ/2` on `G^∨` defined by an involution `θ^∨` of `G^∨`:
`conj ↦ θ^∨`. Its L-group `G^L = G^∨ ⋊ ℤ/2` is `SemidirectLGroup (involutionAction θ hθ)`.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def involutionAction (θ : Aut N) (hθ : θ * θ = 1) : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N where
  toFun γ := if γ = 1 then 1 else θ
  map_one' := if_pos rfl
  map_mul' γ δ := by
    have key (γ : ℂ ≃ₐ[ℝ] ℂ) : γ = 1 ∨ γ = Complex.conjAe := by
      rcases Complex.real_algHom_eq_id_or_conj γ.toAlgHom with h | h
      · exact Or.inl (AlgEquiv.ext fun z => DFunLike.congr_fun h z)
      · exact Or.inr (AlgEquiv.ext fun z => DFunLike.congr_fun h z)
    have hc : Complex.conjAe * Complex.conjAe = 1 :=
      AlgEquiv.ext fun z => Complex.conj_conj z
    have hne : Complex.conjAe ≠ 1 := fun h => by
      have h' := DFunLike.congr_fun h Complex.I
      simp only [Complex.conjAe_coe, Complex.conj_I, AlgEquiv.one_apply] at h'
      exact absurd (congrArg Complex.im h') (by norm_num)
    rcases key γ with rfl | rfl <;> rcases key δ with rfl | rfl <;>
      simp only [mul_one, one_mul, hc, hne, hθ, if_true, if_false]

variable (act : (ℂ ≃ₐ[ℝ] ℂ) →* Aut N)

/-- The involutions of `G^L(R)` in the non-identity component: `σ ∈ G^L_{-1}(R)`, i.e.
`σ = (g, conj)`, with `σ² = e`.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def lGroupInvolutions (R : CommAlgCat.{u} E) : Set (SemidirectLGroup act R) :=
  {σ | σ.right = Complex.conjAe ∧ σ * σ = 1}

/-- Conjugacy of involutions in `G^L_{-1}(R)` by `G^∨(R)`: `σ ~ τ` iff `τ = n σ n⁻¹` for some
`n ∈ G^∨(R) ⊆ G^L(R)`.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def involutionSetoid (R : CommAlgCat.{u} E) : Setoid (lGroupInvolutions act R) where
  r σ τ := ∃ n : N.obj R, SemidirectProduct.inl n * (σ : SemidirectLGroup act R) *
    (SemidirectProduct.inl n)⁻¹ = (τ : SemidirectLGroup act R)
  iseqv :=
    { refl := fun σ => ⟨1, by rw [map_one, one_mul, inv_one, mul_one]⟩
      symm := fun {σ τ} h => by
        obtain ⟨n, h⟩ := h
        refine ⟨n⁻¹, ?_⟩
        rw [← h, map_inv, inv_inv]
        group
      trans := fun {σ τ ρ} h h' => by
        obtain ⟨n, h⟩ := h
        obtain ⟨m, h'⟩ := h'
        refine ⟨m * n, ?_⟩
        rw [← h', ← h, map_mul]
        group }

/-- The set of involutions `Σ(R) = {σ ∈ G^L_{-1}(R) : σ² = e}/G^∨(R)` of `G^∨` associated with
`θ^∨` (the action `act`); the source's `Σ` is `InvolutionClasses act (.of E E)`, `E = ℂ`.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def InvolutionClasses (R : CommAlgCat.{u} E) : Type u :=
  Quotient (involutionSetoid act R)

/-- The symmetric subgroup `K^∨_σ = (G^∨(R))^σ ⊆ G^∨(R)` of `σ ∈ G^L(R)`: the `n ∈ G^∨(R)`
commuting with `σ` in `G^L(R)`, i.e. for `σ = (g, conj)` the fixed points of `Int(g) ∘ θ^∨`.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def symmetricSubgroup {R : CommAlgCat.{u} E} (σ : SemidirectLGroup act R) :
    Subgroup (N.obj R) :=
  (Subgroup.centralizer {σ}).comap SemidirectProduct.inl

/-- The symmetric subgroup `K^∨_σ = (G^∨)^σ` of `σ ∈ Σ̃ = {σ ∈ G^L_{-1}(E) : σ² = e}` as a group
functor: `R ↦ (G^∨(R))^{σ_R}`, `σ_R = (g_R, conj)` the image of `σ = (g, conj)` along `E → R`.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def symmetricSubgroupFunctor (σ : lGroupInvolutions act (CommAlgCat.of E E)) :
    CommAlgCat.{u} E ⥤ GrpCat.{u} where
  obj R := GrpCat.of (symmetricSubgroup act (⟨(N.map (CommAlgCat.ofHom (Algebra.ofId E R))).hom
    σ.1.left, σ.1.right⟩ : SemidirectLGroup act R))
  map {R R'} f := GrpCat.ofHom (((N.map f).hom.comp (Subgroup.subtype _)).codRestrict _ fun n => by
    let F : SemidirectLGroup act R →* SemidirectLGroup act R' :=
      SemidirectProduct.map (N.map f).hom (MonoidHom.id _) fun γ => by
        ext m
        exact (congrArg (fun h => h.hom m) ((act γ).hom.naturality f)).symm
    have F_inl (m : N.obj R) :
        F (SemidirectProduct.inl m) = SemidirectProduct.inl ((N.map f).hom m) :=
      SemidirectProduct.map_inl _ _ _ m
    have hι : CommAlgCat.ofHom (Algebra.ofId E R) ≫ f = CommAlgCat.ofHom (Algebra.ofId E R') :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    have hσ : F ⟨(N.map (CommAlgCat.ofHom (Algebra.ofId E R))).hom σ.1.left,
        σ.1.right⟩ =
        ⟨(N.map (CommAlgCat.ofHom (Algebra.ofId E R'))).hom σ.1.left,
          σ.1.right⟩ := by
      refine SemidirectProduct.ext ?_ rfl
      change (N.map f).hom ((N.map _).hom _) = (N.map _).hom _
      rw [← hι, N.map_comp]
      rfl
    have h := congrArg F (Subgroup.mem_centralizer_singleton_iff.1 n.2)
    rw [map_mul, map_mul, hσ, F_inl] at h
    exact Subgroup.mem_centralizer_singleton_iff.2 h)
  map_id R := GrpCat.ext fun n => Subtype.ext (congrArg (fun h => h.hom n.1) (N.map_id R))
  map_comp f g := GrpCat.ext fun n => Subtype.ext (congrArg (fun h => h.hom n.1) (N.map_comp f g))

/-- The inclusion `K^∨_σ ↪ G^∨` of group functors.
See more: ben-zvi-nadler-betti, p. 17, prose.
Catalogue: rt-def-symmetric-subgroup-real-form-datum. -/
def symmetricSubgroupIncl (σ : lGroupInvolutions act (CommAlgCat.of E E)) :
    symmetricSubgroupFunctor act σ ⟶ N where
  app _ := GrpCat.ofHom (Subgroup.subtype _)
  naturality _ _ _ := rfl

end LanglandsDual
