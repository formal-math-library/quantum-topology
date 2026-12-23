import Canon.RepresentationTheory.Algebraic.RepresentationRing
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.RepresentationTheory.Character

universe u v

open CategoryTheory

namespace RepresentationRingCharacterHom

/-- There is a ring map `φ : K(Rep Γ) → (Γ → k)` from the Grothendieck ring of finite-dimensional
representations (relations from short exact sequences) to the `k`-valued functions on `Γ` with
`φ [V] = χ_V` for every finite-dimensional representation `V`, where `χ_V (g)` is the trace of
`g` acting on `V`. So the class `[V]` determines the character of `V`; the class is an element
of the Grothendieck ring, the character a function on `Γ`, and `φ` passes from the first to the
second. It exists because the character is compatible with the relations and multiplicative on
tensor products, and the character of the trivial line is `1`.
Catalogue: rt-def-representation-ring-2. -/
theorem exists_characterHom (k : Type u) [Field k] (Γ : Type v) [Group Γ] :
    ∃ φ : FDRep.ExactGrothendieckRing k Γ →+* (Γ → k),
      ∀ V : FDRep k Γ, φ (FDRep.ExactGrothendieckRing.of V) = V.character := by
  let χ : Skeleton (FDRep k Γ) →* (Γ → k) :=
    { toFun := fun X => ((fromSkeleton (FDRep k Γ)).obj X).character
      map_one' := by
        rw [Skeleton.one_eq, FDRep.char_iso (fromSkeletonToSkeletonIso _)]
        funext g
        change LinearMap.trace k k LinearMap.id = 1
        rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
      map_mul' := fun X Y => by
        rw [Skeleton.mul_eq, FDRep.char_iso (fromSkeletonToSkeletonIso _), FDRep.char_tensor]
        rfl }
  have hof : ∀ X : FDRep k Γ,
      FreeAbelianGroup.liftMonoid χ (FreeAbelianGroup.of (toSkeleton X)) = X.character :=
    fun X => (FreeAbelianGroup.lift_apply_of _ _).trans
      (FDRep.char_iso (fromSkeletonToSkeletonIso X))
  have htr : ∀ {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
      [Module k V₂] [AddCommGroup V₃] [Module k V₃] [FiniteDimensional k V₁]
      [FiniteDimensional k V₂] [FiniteDimensional k V₃] (f : V₁ →ₗ[k] V₂) (p : V₂ →ₗ[k] V₃),
      Function.Injective f → Function.Surjective p → LinearMap.range f = LinearMap.ker p →
      ∀ (φ₁ : V₁ →ₗ[k] V₁) (φ₂ : V₂ →ₗ[k] V₂) (φ₃ : V₃ →ₗ[k] V₃),
      (∀ x, φ₂ (f x) = f (φ₁ x)) → (∀ x, p (φ₂ x) = φ₃ (p x)) →
      LinearMap.trace k V₂ φ₂ = LinearMap.trace k V₁ φ₁ + LinearMap.trace k V₃ φ₃ := by
    intro V₁ V₂ V₃ _ _ _ _ _ _ _ _ _ f p hf hp hfp φ₁ φ₂ φ₃ h₁ h₃
    obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range f)
    set P := LinearMap.range f
    let pP := P.projectionOnto Q hQ
    let pQ := Q.projectionOnto P hQ.symm
    have hx : ∀ x, (pP x : V₂) + (pQ x : V₂) = x :=
      Submodule.projection_add_projection_eq_self hQ
    have hc : ∀ (R : Submodule k V₂) (q : V₂ →ₗ[k] R),
        LinearMap.trace k V₂ (φ₂ ∘ₗ R.subtype ∘ₗ q) =
          LinearMap.trace k R (q ∘ₗ φ₂ ∘ₗ R.subtype) := fun R q => by
      rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    have hid : (P.subtype ∘ₗ pP) + (Q.subtype ∘ₗ pQ) = LinearMap.id := LinearMap.ext hx
    have h0 : LinearMap.trace k V₂ φ₂ = LinearMap.trace k _ (pP ∘ₗ φ₂ ∘ₗ P.subtype) +
        LinearMap.trace k _ (pQ ∘ₗ φ₂ ∘ₗ Q.subtype) := by
      conv_lhs => rw [← LinearMap.comp_id φ₂, ← hid]
      rw [LinearMap.comp_add, map_add, hc, hc]
    let e₁ := LinearEquiv.ofInjective f hf
    have e₁_apply : ∀ x, (e₁ x : V₂) = f x := fun x => rfl
    have h2 : pP ∘ₗ φ₂ ∘ₗ P.subtype = e₁.conj φ₁ := by
      refine LinearMap.ext fun y => ?_
      obtain ⟨x, rfl⟩ := e₁.surjective y
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, Submodule.coe_subtype, e₁_apply, h₁]
      exact Submodule.projectionOnto_apply_left hQ ⟨f (φ₁ x), LinearMap.mem_range_self f _⟩
    have hinj : Function.Injective (p ∘ₗ Q.subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, ← hfp,
        ← Submodule.disjoint_iff_comap_eq_bot]
      exact hQ.symm.disjoint
    have hPp : ∀ x, p (pP x : V₂) = 0 := fun x => by
      rw [← LinearMap.mem_ker, ← hfp]
      exact (pP x).2
    have hsurj : Function.Surjective (p ∘ₗ Q.subtype) := fun z => by
      obtain ⟨x, rfl⟩ := hp z
      refine ⟨pQ x, ?_⟩
      change p (pQ x : V₂) = p x
      conv_rhs => rw [← hx x]
      rw [map_add, hPp, zero_add]
    let e₃ := LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩
    have h3 : e₃.conj (pQ ∘ₗ φ₂ ∘ₗ Q.subtype) = φ₃ := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨y, rfl⟩ := e₃.surjective z
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      change p (pQ (φ₂ y) : V₂) = φ₃ (p y)
      rw [← h₃]
      conv_rhs => rw [← hx (φ₂ y)]
      rw [map_add, hPp, zero_add]
    rw [h0, h2, LinearMap.trace_conj', ← h3, LinearMap.trace_conj']
  have hchar : ∀ S : ShortComplex (FDRep k Γ), S.ShortExact →
      S.X₂.character = S.X₁.character + S.X₃.character := by
    intro S hS
    let F : FDRep k Γ ⥤ ModuleCat k :=
      Action.forget (FGModuleCat k) Γ ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
    have : Limits.PreservesFiniteLimits F := Limits.comp_preservesFiniteLimits _ _
    have : Limits.PreservesFiniteColimits F := Limits.comp_preservesFiniteColimits _ _
    have hS' := hS.map_of_exact F
    have : FiniteDimensional k (S.map F).X₁ := inferInstanceAs (FiniteDimensional k S.X₁)
    have : FiniteDimensional k (S.map F).X₂ := inferInstanceAs (FiniteDimensional k S.X₂)
    have : FiniteDimensional k (S.map F).X₃ := inferInstanceAs (FiniteDimensional k S.X₃)
    funext g
    exact htr (S.map F).f.hom (S.map F).g.hom
      hS'.moduleCat_injective_f hS'.moduleCat_surjective_g hS'.exact.moduleCat_range_eq_ker
      (S.X₁.ρ g) (S.X₂.ρ g) (S.X₃.ρ g)
      (fun x => (LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (S.f.comm g)) x).symm)
      (fun x => LinearMap.congr_fun (congrArg (fun φ => φ.hom.hom) (S.g.comm g)) x)
  refine ⟨Ideal.Quotient.lift _ (FreeAbelianGroup.liftMonoid χ) fun x hx => ?_, fun V => ?_⟩
  · refine RingHom.mem_ker.mp ((Ideal.span_le.mpr fun y hy => ?_) hx)
    obtain ⟨S, hS, rfl⟩ := hy
    refine RingHom.mem_ker.mpr ?_
    rw [map_sub, map_sub, hof, hof, hof, hchar S hS]
    abel
  · rw [FDRep.ExactGrothendieckRing.of, Ideal.Quotient.lift_mk]
    exact hof V

end RepresentationRingCharacterHom
