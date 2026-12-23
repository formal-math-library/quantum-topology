/-
Tests for the local system of a representation of the fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Published2.LocalCoefficients.OfRepresentation

/-!
# Tests for the local system of a representation of the fundamental group

* The loops at the base point act by the representation.
* Every local system is isomorphic to the one of its monodromy representation, and two
  representations have isomorphic systems exactly when they are isomorphic, whatever paths are
  chosen.
* The trivial representation gives the constant system; a system on the circle that is not constant.
-/

namespace Published2.LocalCoefficients.OfRepresentationTests

universe u v w

open CategoryTheory FundamentalGroupoid

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {x₀ : X} {A B : Type w}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (γ γ' : ∀ x, Path.Homotopic.Quotient x₀ x)

/-- An element of the group acts in a representation by a linear equivalence. -/
def act {G : Type*} [Group G] (ρ : Representation R G A) (g : G) : A ≃ₗ[R] A :=
  LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.asGroupHom g)

/-- Value: if the path chosen for the base point is constant, then the loops at the base point act
by the representation. -/
theorem map_loop (h : γ x₀ = .refl x₀) (ρ : Representation R (FundamentalGroup X x₀) A)
    (g : FundamentalGroup X x₀) (a : A) : (ofRepresentation γ ρ).map g a = ρ g a := by
  change ρ (fromPath (γ x₀) ≫ g ≫ Groupoid.inv (fromPath (γ x₀))) a = _
  have h1 : fromPath (γ x₀) = 𝟙 _ := h
  rw [h1, Groupoid.inv_eq_inv, IsIso.inv_id, Category.comp_id, Category.id_comp]

/-- Value: the trivial representation gives the constant system. -/
theorem ofRepresentation_trivial :
    ofRepresentation γ (Representation.trivial R (FundamentalGroup X x₀) A) =
      constant X (ModuleCat.of R A) :=
  rfl

/-- Property: the local systems of two representations are isomorphic exactly when the
representations are.  In particular the choice of the paths does not matter. -/
theorem nonempty_iso_iff (ρ : Representation R (FundamentalGroup X x₀) A)
    (σ : Representation R (FundamentalGroup X x₀) B) :
    Nonempty (ofRepresentation γ ρ ≅ ofRepresentation γ' σ) ↔
      ∃ e : A ≃ₗ[R] B, ∀ g a, e (ρ g a) = σ g (e a) := by
  constructor
  · rintro ⟨i⟩
    let p : FundamentalGroup X x₀ := fromPath (γ x₀)
    let q : FundamentalGroup X x₀ := fromPath (γ' x₀)
    let e₀ : A ≃ₗ[R] B := (i.app ⟨x₀⟩).toLinearEquiv
    have h : ∀ (g : FundamentalGroup X x₀) a, e₀ (ρ (p⁻¹ * g * p) a) = σ (q⁻¹ * g * q) (e₀ a) :=
      fun g a => ConcreteCategory.congr_hom (i.hom.naturality g) a
    refine ⟨(act ρ p⁻¹).trans (e₀.trans (act σ q)), fun g a => ?_⟩
    change σ q (e₀ (ρ p⁻¹ (ρ g a))) = σ g (σ q (e₀ (ρ p⁻¹ a)))
    have h1 := h g (ρ p⁻¹ a)
    simp only [← Module.End.mul_apply, ← map_mul] at h1 ⊢
    rw [show p⁻¹ * g = p⁻¹ * g * p * p⁻¹ by group, h1, ← Module.End.mul_apply, ← map_mul]
    group
  · rintro ⟨e, he⟩
    let d (x : FundamentalGroupoid X) : FundamentalGroup X x₀ :=
      fromPath (γ x.as) ≫ Groupoid.inv (fromPath (γ' x.as))
    refine ⟨NatIso.ofComponents (fun x => (e.trans (act σ (d x))).toModuleIso) fun {x y} c => ?_⟩
    refine ModuleCat.hom_ext (LinearMap.ext fun a : A => ?_)
    change σ (d y) (e (ρ _ a)) = σ _ (σ (d x) (e a))
    rw [he]
    simp only [← Module.End.mul_apply, ← map_mul, End.mul_def]
    simp [d]

/-- Property: every local system is the one of a representation, its monodromy at the base point. -/
theorem exists_iso_ofRepresentation (L : LocalSystem.{u, v, w} R X) :
    ∃ ρ : Representation R (FundamentalGroup X x₀) (L.obj ⟨x₀⟩),
      (∀ g a, ρ g a = L.map g a) ∧ Nonempty (L ≅ ofRepresentation γ ρ) := by
  let ρ : Representation R (FundamentalGroup X x₀) (L.obj ⟨x₀⟩) :=
    { toFun := fun g => (L.map g).hom
      map_one' := congrArg ModuleCat.Hom.hom (L.map_id ⟨x₀⟩)
      map_mul' := fun g h => (congrArg ModuleCat.Hom.hom (L.map_comp h g) :) }
  refine ⟨ρ, fun _ _ => rfl, ⟨NatIso.ofComponents
    (fun x => (asIso (L.map (fromPath (γ x.as)))).symm) fun {x y} c => ?_⟩⟩
  change L.map c ≫ inv (L.map (fromPath (γ y.as))) = inv (L.map (fromPath (γ x.as))) ≫
    L.map (fromPath (γ x.as) ≫ c ≫ Groupoid.inv (fromPath (γ y.as)))
  rw [L.map_comp, L.map_comp, IsIso.inv_hom_id_assoc, Groupoid.inv_eq_inv, L.map_inv]

/-- The representation of the fundamental group of the circle on `ℤ` in which the loop that runs
once around the circle acts by the sign `-1`. -/
noncomputable def signRepresentation : Representation ℤ (FundamentalGroup Circle 1) ℤ :=
  (DistribMulAction.toModuleEnd ℤ ℤ).comp
    ((zpowersHom ℤˣ (-1)).comp (Circle.fundamentalGroupEquiv 1).toMonoidHom)

/-- Example: the local system of the sign representation on the circle, that of the Möbius band, is
not constant. -/
theorem isEmpty_iso_constant (γ : ∀ x, Path.Homotopic.Quotient (1 : Circle) x)
    (M : ModuleCat.{0} ℤ) :
    IsEmpty (ofRepresentation γ signRepresentation ≅ constant Circle M) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨e, he⟩ := (nonempty_iso_iff γ γ signRepresentation
    (Representation.trivial ℤ (FundamentalGroup Circle 1) M)).1 ⟨i⟩
  have h := e.injective (he ((Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)) 1)
  have h1 : signRepresentation ((Circle.fundamentalGroupEquiv 1).symm (Multiplicative.ofAdd 1)) 1 =
      -1 := by
    simp [signRepresentation]
  rw [h1] at h
  norm_num at h

end Published2.LocalCoefficients.OfRepresentationTests
