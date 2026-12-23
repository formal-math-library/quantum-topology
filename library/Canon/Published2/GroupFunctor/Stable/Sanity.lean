/-
Tests of the stable submodules of a representation of a group functor.
-/
import Canon.Published2.GroupFunctor.Rep.Sanity
import Canon.Published2.GroupFunctor.Stable
import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Tests: stable submodules

* The zero submodule, the whole module and the range of a morphism are stable.
* The first coordinate axis of the plane is not stable under the general linear group.
* For a constant group functor the stable submodules are Mathlib's subrepresentations.
* The action on a stable submodule is the one that makes the inclusion a morphism.
* If the multiplicative group acts on `V` with weight `m`, it does so on every subrepresentation.
* Over a field every stable subspace is a subrepresentation.
-/

namespace Published2.GroupFunctor.StableTest

universe u

open CategoryTheory TensorProduct RepTest

noncomputable section

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} (V : Rep G)

/-! ### Stable submodules -/

theorem isStable_bot : V.IsStable ⊥ := fun R g x hx => by
  rw [Submodule.baseChange_bot, Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

theorem isStable_top : V.IsStable ⊤ := fun R g x _ => by
  rw [Submodule.baseChange_top]
  exact Submodule.mem_top

/-- The range of a morphism is stable. -/
theorem isStable_range {V W : Rep G} (f : V ⟶ W) :
    W.IsStable (LinearMap.range (Rep.Hom.toLinearMap f)) := by
  refine Rep.isStable_of_one_tmul fun R g w hw => ?_
  obtain ⟨v, rfl⟩ := hw
  have h : W.act R g (f.1.baseChange R (1 ⊗ₜ v)) = f.1.baseChange R (V.act R g (1 ⊗ₜ v)) :=
    LinearMap.congr_fun (f.2 R g) (1 ⊗ₜ v)
  rw [LinearMap.baseChange_tmul] at h
  refine h ▸ ?_
  induction V.act R g (1 ⊗ₜ v) using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul r x => exact Submodule.tmul_mem_baseChange_of_mem r ⟨x, rfl⟩
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- A linear map that vanishes on `N` vanishes on the image of `R ⊗ N` after the base change. -/
theorem baseChange_apply_eq_zero {R V W : Type u} [CommRing R] [Algebra k R] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {N : Submodule k V} (f : V →ₗ[k] W)
    (hf : f ∘ₗ N.subtype = 0) {x : R ⊗[k] V} (hx : x ∈ N.baseChange R) : f.baseChange R x = 0 := by
  obtain ⟨y, rfl⟩ := hx
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hf, LinearMap.baseChange_zero,
    LinearMap.zero_apply]

/-- The first axis of the plane is not stable under the general linear group. -/
theorem not_isStable_axis (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ (natural k (k × k)).IsStable (LinearMap.range (LinearMap.inl k k k)) := fun h => by
  let g : LinearMap.GeneralLinearGroup k (k ⊗[k] (k × k)) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv
      ((LinearEquiv.prodComm k k k).baseChange k k (k × k) (k × k))
  have h1 : (1 : k) ⊗ₜ[k] ((0 : k), (1 : k)) ∈
      (LinearMap.range (LinearMap.inl k k k)).baseChange k :=
    h (CommAlgCat.of k k) g (1 ⊗ₜ (1, 0)) (Submodule.tmul_mem_baseChange_of_mem 1 ⟨1, rfl⟩)
  have h2 := baseChange_apply_eq_zero (LinearMap.snd k k k) (by
    ext ⟨_, x, rfl⟩
    rfl) h1
  exact one_ne_zero ((one_mul (1 : k)).symm.trans (congrArg (TensorProduct.lid k k) h2))

/-- For a group `Γ` the stable submodules are Mathlib's subrepresentations. -/
theorem isStable_ofRepresentation_iff {Γ V : Type u} [Group Γ] [AddCommGroup V] [Module k V]
    (ρ : Representation k Γ V) (N : Submodule k V) :
    (ofRepresentation ρ).IsStable N ↔ ∃ U : Subrepresentation ρ, U.toSubmodule = N := by
  refine ⟨fun h => ⟨⟨N, fun g v hv => ?_⟩, rfl⟩, ?_⟩
  · have h1 : (1 : k) ⊗ₜ[k] ρ g v ∈ N.baseChange k :=
      h (CommAlgCat.of k k) g (1 ⊗ₜ v) (Submodule.tmul_mem_baseChange_of_mem 1 hv)
    have h2 := congrArg (TensorProduct.lid k (V ⧸ N)) (baseChange_apply_eq_zero N.mkQ
      (LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero N).2 x.2) h1)
    rw [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, one_smul, map_zero] at h2
    exact (Submodule.Quotient.mk_eq_zero N).1 h2
  · rintro ⟨U, rfl⟩
    exact Rep.isStable_of_one_tmul fun R (g : Γ) v hv =>
      Submodule.tmul_mem_baseChange_of_mem (1 : R) (U.apply_mem_toSubmodule g hv)

/-! ### The action on a stable submodule -/

/-- The inclusion of a stable submodule is a morphism of representations, and no other action on the
submodule makes it one. -/
theorem subrep_eq_iff {V : Rep G} {N : Submodule k V} (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R))
    (R : CommAlgCat.{u} k) (g : G.obj R) (f : R ⊗[k] N →ₗ[R] R ⊗[k] N) :
    f = (Rep.subrep hN hi).act R g ↔
      V.act R g ∘ₗ N.subtype.baseChange R = N.subtype.baseChange R ∘ₗ f := by
  have h (x : R ⊗[k] N) : N.subtype.baseChange R ((Rep.subrep hN hi).act R g x) =
      V.act R g (N.subtype.baseChange R x) :=
    apply_stableEnd (V.act R) (N.subtype.baseChange R) (hi R) (hN.act_mem_range R) g x
  refine ⟨fun hf => LinearMap.ext fun x => ?_, fun hf => LinearMap.ext fun x => hi R ?_⟩
  · rw [hf]
    exact (h x).symm
  · exact (LinearMap.congr_fun hf x).symm.trans (h x).symm

/-- If every unit `t` acts on `V` as the scalar `t ^ m`, it does so on every subrepresentation. -/
theorem subrep_act_of_weight {k : Type u} [CommRing k] (m : ℤ) (V : Rep (unitsFunctor k))
    (hV : ∀ (R : CommAlgCat.{u} k) (t : Rˣ) (x : R ⊗[k] V), V.act R t x = ((t ^ m : Rˣ) : R) • x)
    {N : Submodule k V} (hN : V.IsStable N)
    (hi : ∀ R : CommAlgCat.{u} k, Function.Injective (N.subtype.baseChange R))
    (R : CommAlgCat.{u} k) (t : Rˣ) (x : R ⊗[k] N) :
    (Rep.subrep hN hi).act R t x = ((t ^ m : Rˣ) : R) • x := hi R <|
  (apply_stableEnd (V.act R) (N.subtype.baseChange R) (hi R) (hN.act_mem_range R) t x).trans
    ((hV R t _).trans (map_smul _ _ _).symm)

/-- Over a field every stable subspace is a subrepresentation. -/
def subrepOfField {k : Type u} [Field k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {V : Rep G}
    {N : Submodule k V} (hN : V.IsStable N) : Rep G :=
  Rep.subrep hN fun _ => injective_baseChange_subtype N

end

end Published2.GroupFunctor.StableTest
