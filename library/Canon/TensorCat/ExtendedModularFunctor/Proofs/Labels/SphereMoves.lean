/-
Spheres and the twist and braiding moves for all labels.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Gluing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Moves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Sphere
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.WordMap

/-!
# Spheres for all labels

A standard sphere gives the morphisms from the unit into the product of arbitrary labels, and on
it the twist and braiding moves act by the twist and the braiding of these labels.

## Main definitions

* `BordismPresentation.ModularFunctor.LabelCore.sphereExt`: the isomorphism.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The products of one family along two equal numberings agree. -/
theorem tensorWordMap_congr {ι : Type} {X Y : ι → C} (φ : ∀ i, X i ⟶ Y i) {n : ℕ}
    {o o' : Fin n → ι} (h : o = o')
    (p : (List.ofFn fun k => X (o k)) = List.ofFn fun k => X (o' k))
    (q : (List.ofFn fun k => Y (o k)) = List.ofFn fun k => Y (o' k)) :
    tensorWordMap (fun k => φ (o k)) ≫ eqToHom (congrArg tensorWord q) =
      eqToHom (congrArg tensorWord p) ≫ tensorWordMap fun k => φ (o' k) := by
  subst h
  simp

variable [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}

namespace LabelCore

variable (core : LabelCore θ r)

attribute [local instance] indexFintype

/-- The extended space of a standard sphere is the morphisms from the unit into the word. -/
def sphereExt {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (l : S.index → C) :
    core.ExtSpace S l ≃ₗ[ℂ] (𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k))) :=
  (Labels.Ext.wordEquiv P.order (𝟙_ C) (fun lab => core.sphereIso P lab) l).symm

/-- The values of a morphism into the word. -/
theorem sphereExt_symm_apply {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (l : S.index → C) (u : 𝟙_ C ⟶ tensorWord (List.ofFn fun k => l (P.order k)))
    (lab : S.index → SimpleClass C) (φ : ∀ i, l i ⟶ (lab i).out) :
    (core.sphereExt P l).symm u lab φ =
      (core.sphereIso P lab).symm (u ≫ tensorWordMap fun k => φ (P.order k)) :=
  rfl

/-- The isomorphisms of spheres are natural in the labels. -/
theorem sphereExt_natural {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    {l l' : S.index → C} (η : l ⟶ l') (x : core.ExtSpace S l) :
    core.sphereExt P l' (Labels.Ext.map η x) =
      core.sphereExt P l x ≫ tensorWordMap fun k => η (P.order k) := by
  obtain ⟨u, rfl⟩ := (core.sphereExt P l).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  exact Labels.Ext.map_wordEquiv P.order (𝟙_ C) (fun lab => core.sphereIso P lab) l η u

/-- The isomorphisms do not depend on the model of the sphere. -/
theorem sphereExt_map {S S' : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (P' : StandardSphere S' n) (f : Morphism S S')
    (h : S.surface.carrier ≃ₜ S'.surface.carrier) (h1 : f.IsRepresentedBy h) (h2 : f.weight = 0)
    (h3 : ∀ z, h (P.model z) = P'.model z) (h4 : ∀ k, f.perm (P.order k) = P'.order k)
    (l : S'.index → C)
    (hl : (List.ofFn fun k => l (f.perm (P.order k))) = List.ofFn fun k => l (P'.order k))
    (x : core.ExtSpace S fun i => l (f.perm i)) :
    core.sphereExt P' l (core.mapExt f l x) =
      core.sphereExt P _ x ≫ eqToHom (congrArg tensorWord hl) := by
  obtain ⟨u, rfl⟩ := (core.sphereExt P fun i => l (f.perm i)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  have ho : (fun k => f.perm (P.order k)) = fun k => P'.order k := funext h4
  have hl' : (List.ofFn fun k => (lab (f.perm (P.order k))).out) =
      List.ofFn fun k => (lab (P'.order k)).out :=
    congrArg (fun o : Fin n → S'.index => List.ofFn fun k => (lab (o k)).out) ho
  rw [mapExt_apply, sphereExt_symm_apply, sphereExt_symm_apply, LinearEquiv.eq_symm_apply,
    core.sphereIso_map P P' f h h1 h2 h3 h4 lab hl', LinearEquiv.apply_symm_apply]
  simp only [Category.assoc]
  exact congrArg (u ≫ ·) (tensorWordMap_congr φ ho hl hl')

/-- The twist move for all labels. -/
theorem twistExt {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (A : List C) (V : C)
    (B : List C) (f : Morphism S S) (h : S.surface.carrier ≃ₜ S.surface.carrier)
    (h1 : f.IsRepresentedBy h) (h2 : f.weight = 0) (h3 : P.IsTurnAt A.length h)
    (l : S.index → C) (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: B)
    (ht : A ++ V :: B = List.ofFn fun k => l (P.order k))
    (x : core.ExtSpace S fun i => l (f.perm i)) :
    core.sphereExt P l (core.mapExt f l x) = core.sphereExt P _ x ≫
      eqToHom (congrArg tensorWord hs) ≫ twistAt θ A V B ≫ eqToHom (congrArg tensorWord ht) := by
  obtain ⟨u, rfl⟩ := (core.sphereExt P fun i => l (f.perm i)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  have ho : (fun k => f.perm (P.order k)) = fun k => P.order k :=
    funext fun k => Labels.perm_of_isTurnAt P h1 h3 _
  have hl' : (List.ofFn fun k => (lab (f.perm (P.order k))).out) =
      List.ofFn fun k => (lab (P.order k)).out :=
    congrArg (fun o : Fin n → S.index => List.ofFn fun k => (lab (o k)).out) ho
  obtain ⟨A', V', B', hs', hA, hnat⟩ :=
    Labels.exists_twistAt_natural θ (fun k => φ (f.perm (P.order k))) hs
  rw [mapExt_apply, sphereExt_symm_apply, sphereExt_symm_apply, LinearEquiv.eq_symm_apply,
    core.twist P A' V' B' f h h1 h2 (hA ▸ h3) lab hs' (hs'.symm.trans hl'),
    LinearEquiv.apply_symm_apply]
  simp only [Category.assoc]
  refine congrArg (u ≫ ·) ?_
  have hc := tensorWordMap_congr φ ho (hs.trans ht) hl'
  have hnat' := congrArg (· ≫ eqToHom (congrArg tensorWord hl')) hnat
  simp only [Category.assoc, hc, eqToHom_trans, eqToHom_trans_assoc] at hnat'
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hnat'.symm

/-- The braiding move for all labels. -/
theorem braidingExt {S T : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    (Q : StandardSphere T n) (A : List C) (V W : C) (B : List C) (f : Morphism S T)
    (h : S.surface.carrier ≃ₜ T.surface.carrier) (h1 : f.IsRepresentedBy h) (h2 : f.weight = 0)
    (h3 : P.IsHalfTwistAt Q A.length h) (l : T.index → C)
    (hs : (List.ofFn fun k => l (f.perm (P.order k))) = A ++ V :: W :: B)
    (ht : A ++ W :: V :: B = List.ofFn fun k => l (Q.order k))
    (x : core.ExtSpace S fun i => l (f.perm i)) :
    core.sphereExt Q l (core.mapExt f l x) = core.sphereExt P _ x ≫
      eqToHom (congrArg tensorWord hs) ≫ braidAt A V W B ≫ eqToHom (congrArg tensorWord ht) := by
  obtain ⟨u, rfl⟩ := (core.sphereExt P fun i => l (f.perm i)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  have hη : ∀ i j : Fin n, (j : ℕ) = Equiv.swap A.length (A.length + 1) (i : ℕ) →
      Arrow.mk (φ (Q.order i)) = Arrow.mk (φ (f.perm (P.order j))) := fun i j hij =>
    congrArg (fun k => Arrow.mk (φ k)) (Labels.perm_of_isHalfTwistAt P Q h1 h3
      (by rw [hij, Equiv.swap_apply_self])).symm
  obtain ⟨A', V', W', B', hs', ht', hA, hnat⟩ := Labels.exists_braidAt_natural
    (fun k => φ (f.perm (P.order k))) (fun k => φ (Q.order k)) hη hs ht
  rw [mapExt_apply, sphereExt_symm_apply, sphereExt_symm_apply, LinearEquiv.eq_symm_apply,
    core.braiding P Q A' V' W' B' f h h1 h2 (hA ▸ h3) lab hs' ht', LinearEquiv.apply_symm_apply]
  simp only [Category.assoc] at hnat ⊢
  exact congrArg (u ≫ ·) hnat.symm

end LabelCore

end BordismPresentation.ModularFunctor

end
