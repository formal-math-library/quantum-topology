/-
Piecewise-linear homeomorphisms between subsets of normed spaces.
-/
import Canon.PL.Map
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Piecewise-linear homeomorphisms

Compact polyhedra are subsets of real normed spaces, and the maps between them are the
piecewise-linear ones of `PL.IsPLMap`.

## Main definitions

* `PLBlob.IsPL f`: the map `f` between subsets of normed spaces is piecewise linear.
* `PLBlob.PLHomeo P Q`: the piecewise-linear homeomorphisms from `P` to `Q`.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace PLBlob

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A map between subsets of real normed spaces is piecewise linear. -/
def IsPL {P : Set V} {Q : Set W} (f : P → Q) : Prop :=
  PL.IsPLMap 𝓘(ℝ, W) fun x => (f x : W)

/-- A map is piecewise linear if it is continuous and near every point a selection among finitely
many affine maps. -/
theorem isPL_iff {P : Set V} {Q : Set W} {f : P → Q} :
    IsPL f ↔ Continuous f ∧
      ∀ x, PL.IsAffineSelectionAt (Subtype.val : P → V) (fun y => (f y : W)) x := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨continuous_induced_rng.2 hc,
      fun p => h _ (PL.plGroupoid 𝓘(ℝ, W)).id_mem_maximalAtlas p (mem_univ _)⟩
  · rintro ⟨hc, h⟩
    refine ⟨continuous_subtype_val.comp hc, fun e he p hp => ?_⟩
    have hmem : e ∈ PL.plGroupoid 𝓘(ℝ, W) := by
      have := (PL.plGroupoid 𝓘(ℝ, W)).compatible_of_mem_maximalAtlas
        (PL.plGroupoid 𝓘(ℝ, W)).id_mem_maximalAtlas he
      simpa using this
    exact (hmem.1 _ hp).comp (f' := fun q => (f q : W)) (h p)
      (continuous_subtype_val.comp hc).continuousAt

theorem IsPL.continuous {P : Set V} {Q : Set W} {f : P → Q} (hf : IsPL f) : Continuous f :=
  (isPL_iff.1 hf).1

theorem IsPL.comp {P : Set V} {Q : Set W} {R : Set U} {g : Q → R} {f : P → Q} (hg : IsPL g)
    (hf : IsPL f) : IsPL (g ∘ f) :=
  isPL_iff.2 ⟨hg.continuous.comp hf.continuous, fun x =>
    PL.IsAffineSelectionAt.comp (f' := f) (κ := Subtype.val) ((isPL_iff.1 hg).2 (f x))
      ((isPL_iff.1 hf).2 x) hf.continuous.continuousAt⟩

/-- A continuous map given by an affine map is piecewise linear. -/
theorem isPL_of_affine {P : Set V} {Q : Set W} {f : P → Q} (hf : Continuous f) (a : V →ᵃ[ℝ] W)
    (ha : ∀ x : P, (f x : W) = a x) : IsPL f :=
  isPL_iff.2 ⟨hf, fun _ => PL.isAffineSelectionAt_of_eventually_eq_affine a
    (Filter.Eventually.of_forall ha)⟩

theorem isPL_id {P : Set V} : IsPL (id : P → P) :=
  isPL_of_affine continuous_id (AffineMap.id ℝ V) fun _ => rfl

theorem isPL_inclusion {P Q : Set V} (h : P ⊆ Q) : IsPL (inclusion h) :=
  isPL_of_affine (continuous_inclusion h) (AffineMap.id ℝ V) fun _ => rfl

/-- Piecewise linearity does not depend on the target. -/
theorem isPL_iff_val {P : Set V} {Q Q' : Set W} {f : P → Q} {g : P → Q'}
    (h : ∀ x, (f x : W) = g x) : IsPL f ↔ IsPL g := by
  rw [IsPL, IsPL, funext h]

/-- A **piecewise-linear homeomorphism** between subsets of real normed spaces: a homeomorphism
that is piecewise linear in both directions.

See more: morrison-walker-blob-complex p.13 ; morrison-walker-blob-complex p.14 -/
structure PLHomeo (P : Set V) (Q : Set W) extends P ≃ₜ Q where
  isPL_toFun : IsPL toFun
  isPL_invFun : IsPL invFun

namespace PLHomeo

variable {P : Set V} {Q : Set W} {R : Set U}

instance : EquivLike (PLHomeo P Q) P Q where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e e' h h' := by
    obtain ⟨⟨e, _, _⟩, _, _⟩ := e
    obtain ⟨⟨e', _, _⟩, _, _⟩ := e'
    congr
    exact Equiv.coe_fn_injective h

instance : HomeomorphClass (PLHomeo P Q) P Q where
  map_continuous e := e.continuous_toFun
  inv_continuous e := e.continuous_invFun

@[ext] theorem ext {e e' : PLHomeo P Q} (h : ∀ x, e x = e' x) : e = e' := DFunLike.ext _ _ h

@[simp] theorem coe_toHomeomorph (e : PLHomeo P Q) : ⇑e.toHomeomorph = e := rfl

theorem isPL (e : PLHomeo P Q) : IsPL e := e.isPL_toFun

/-- The identity. -/
def refl (P : Set V) : PLHomeo P P where
  toHomeomorph := .refl _
  isPL_toFun := isPL_id
  isPL_invFun := isPL_id

/-- The inverse. -/
def symm (e : PLHomeo P Q) : PLHomeo Q P where
  toHomeomorph := e.toHomeomorph.symm
  isPL_toFun := e.isPL_invFun
  isPL_invFun := e.isPL_toFun

/-- The composite. -/
def trans (e : PLHomeo P Q) (e' : PLHomeo Q R) : PLHomeo P R where
  toHomeomorph := e.toHomeomorph.trans e'.toHomeomorph
  isPL_toFun := e'.isPL_toFun.comp e.isPL_toFun
  isPL_invFun := e.isPL_invFun.comp e'.isPL_invFun

@[simp] theorem refl_apply (x : P) : refl P x = x := rfl
@[simp] theorem trans_apply (e : PLHomeo P Q) (e' : PLHomeo Q R) (x : P) :
    e.trans e' x = e' (e x) := rfl
@[simp] theorem symm_apply_apply (e : PLHomeo P Q) (x : P) : e.symm (e x) = x := e.left_inv x
@[simp] theorem apply_symm_apply (e : PLHomeo P Q) (x : Q) : e (e.symm x) = x := e.right_inv x
theorem symm_symm (e : PLHomeo P Q) : e.symm.symm = e := rfl

/-- The restriction to corresponding subsets. -/
def restrict (e : PLHomeo P Q) {P' : Set V} {Q' : Set W} (hP : P' ⊆ P) (hQ : Q' ⊆ Q)
    (h : ∀ x : P, (x : V) ∈ P' ↔ (e x : W) ∈ Q') : PLHomeo P' Q' where
  toFun x := ⟨e ⟨x, hP x.2⟩, (h _).1 x.2⟩
  invFun y := ⟨e.symm ⟨y, hQ y.2⟩, (h _).2 (by simp)⟩
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
  isPL_toFun := (isPL_iff_val fun _ => rfl).1 (e.isPL.comp (isPL_inclusion hP))
  isPL_invFun := (isPL_iff_val fun _ => rfl).1 (e.symm.isPL.comp (isPL_inclusion hQ))

@[simp] theorem coe_restrict_apply (e : PLHomeo P Q) {P' : Set V} {Q' : Set W} (hP : P' ⊆ P)
    (hQ : Q' ⊆ Q) (h : ∀ x : P, (x : V) ∈ P' ↔ (e x : W) ∈ Q') (x : P') :
    (e.restrict hP hQ h x : W) = e ⟨x, hP x.2⟩ := rfl

/-- An affine homeomorphism of the ambient spaces restricts to a piecewise-linear homeomorphism. -/
def ofAffine (a : V →ᵃ[ℝ] W) (b : W →ᵃ[ℝ] V) (ha : Continuous a) (hb : Continuous b)
    (hP : MapsTo a P Q) (hQ : MapsTo b Q P) (hba : ∀ x ∈ P, b (a x) = x)
    (hab : ∀ y ∈ Q, a (b y) = y) : PLHomeo P Q where
  toFun := hP.restrict a P Q
  invFun := hQ.restrict b Q P
  left_inv x := Subtype.ext (hba x x.2)
  right_inv y := Subtype.ext (hab y y.2)
  continuous_toFun := ha.restrict hP
  continuous_invFun := hb.restrict hQ
  isPL_toFun := isPL_of_affine (ha.restrict hP) a fun _ => rfl
  isPL_invFun := isPL_of_affine (hb.restrict hQ) b fun _ => rfl

@[simp] theorem coe_ofAffine_apply (a : V →ᵃ[ℝ] W) (b : W →ᵃ[ℝ] V) (ha : Continuous a)
    (hb : Continuous b) (hP : MapsTo a P Q) (hQ : MapsTo b Q P) (hba : ∀ x ∈ P, b (a x) = x)
    (hab : ∀ y ∈ Q, a (b y) = y) (x : P) :
    (ofAffine a b ha hb hP hQ hba hab x : W) = a x := rfl

/-- Equal sets. -/
def ofEq {P' : Set V} (h : P = P') : PLHomeo P P' :=
  (refl P).restrict subset_rfl h.symm.subset fun x => by simp [← h]

end PLHomeo

end PLBlob

end
