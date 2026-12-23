/-
Tests for the category `Rep_K(G)` of a connected reductive group.
-/
import Canon.QuantumGroup.RepRational
import Canon.Lemmas.QuantumGroup.RationalLaurent
import Canon.Lemmas.QuantumGroup.RationalRep
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.Tilting.IntegralLattice
import Mathlib.Data.Complex.Basic

/-!
# Tests for `ReductiveDatum.RepRational`

Write `U = G.rationalForm k`, an algebra over `K = k(t)` with generators `E i`, `F i`, `K μ`,
and `Rep_K(G) = G.RepRational k`.

* Every `G`, every `k`: a module over the presented algebra is an object exactly when it is
  locally finite-dimensional and the sum of its weight spaces, in the sense of
  `QuantumGroup.weightSpace`, at the weights `μ ↦ μ x`; the finite-dimensional objects are the
  finite-dimensional modules of type 1; a vector has weight `x` when `K_μ v = t ^ μ x • v`; the
  category is closed under isomorphisms and its morphisms are all module homomorphisms; cyclic
  submodules of objects are finite-dimensional; an object is the direct sum of its weight
  spaces; the eigenvalues of `K_μ` on an object are the powers `t ^ μ x`, `x` in `Λ`, and never
  `-1` when `2 ≠ 0`, so that the one-dimensional modules of the sign characters are not objects.
* Every `G`: the trivial module on a vector space of any dimension is an object, so that there
  are objects of infinite dimension.
* Rank one: the simple module of a dominant highest weight `x` is an object, of dimension
  `⟨x, α^∨⟩ + 1`; the Verma modules are not objects; every dominant weight is a weight of an
  object.
* `SL₂`: the two-dimensional simple module is an object, and `t` is an eigenvalue of `K_(α^∨)`.
* `PGL₂`: the eigenvalues of `K_(α^∨)` are even powers of `t`, so `t` is not one; the
  three-dimensional simple module is an object.
* `GL₂`: the vector representation and the determinant are objects.
* A torus: the two-dimensional module on which the `K_μ` act by unipotent Jordan blocks is not
  an object, although it is finite-dimensional and its only weight is `0`.
* Complex coefficients, the case of the source: the statements on `SL₂` and on the torus,
  without parameters, and an object of `Rep_K(SL₂)` of infinite dimension.
-/

namespace QuantumGroup.ReductiveDatum.RepRationalSanity

universe v uI uΛ uk

open CategoryTheory ModuleCat rationalForm

/-! ### Every reductive datum -/

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k]

/-- A module `V` over the presented algebra, with a compatible action of `K`, has the property
that defines `Rep_K(G)` exactly when every vector lies in a finite-dimensional submodule and `V`
is the sum of its weight spaces at the weights `μ ↦ μ x`, `x` in `Λ`. -/
theorem isRepRational_of_iff (V : Type v) [AddCommGroup V] [inst : Module (RatFunc k) V]
    [Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V]
    [IsScalarTower (RatFunc k) (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V] :
    G.isRepRational k (ModuleCat.of (G.rationalForm k) V) ↔
      (∀ v : V, ∃ N : Submodule (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V,
        v ∈ N ∧ Module.Finite (RatFunc k) (N.restrictScalars (RatFunc k))) ∧
      ⨆ x : Λ, weightSpace (genericParameter k) G.latticeDatum V (AddMonoidHom.eval x) = ⊤ := by
  obtain rfl : Module.restrictScalars (RatFunc k)
      (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V = inst :=
    Module.restrictScalars_eq _ _ _
  exact Iff.rfl

/-- A module `V` over the presented algebra, with a compatible action of `K`, is an object of
`Rep_K(G)` exactly when every vector lies in a finite-dimensional submodule and `V` is the sum
of its weight spaces, in the sense of `QuantumGroup.weightSpace`, at the weights `μ ↦ μ x`,
`x` in `Λ`. -/
theorem exists_obj_eq_of_iff (V : Type v) [AddCommGroup V] [Module (RatFunc k) V]
    [Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V]
    [IsScalarTower (RatFunc k) (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V] :
    (∃ X : G.RepRational k, X.obj = ModuleCat.of (G.rationalForm k) V) ↔
      (∀ v : V, ∃ N : Submodule (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V,
        v ∈ N ∧ Module.Finite (RatFunc k) (N.restrictScalars (RatFunc k))) ∧
      ⨆ x : Λ, weightSpace (genericParameter k) G.latticeDatum V (AddMonoidHom.eval x) = ⊤ := by
  rw [← isRepRational_of_iff]
  exact ⟨fun ⟨X, hX⟩ => hX ▸ X.property, fun h => ⟨⟨_, h⟩, rfl⟩⟩

/-- A vector of an object of `Rep_K(G)` has weight `x` exactly when `K_μ v = t ^ ⟨x, μ⟩ v` for
every coweight `μ`, where `⟨x, μ⟩ = μ x`. -/
theorem mem_weightSpace_iff (X : G.RepRational k) (x : Λ) (v : X.obj) :
    v ∈ rationalForm.weightSpace G k X.obj x ↔
      ∀ μ : Λ →+ ℤ,
        K G k μ • v = ((genericParameter k ^ μ x : (RatFunc k)ˣ) : RatFunc k) • v :=
  Iff.rfl

/-- The trivial module on a vector space `V` over `K`, on which every `E_i` and `F_i` acts by
`0` and every `K_μ` by `1`, is an object of `Rep_K(G)`, whatever the dimension of `V`. -/
theorem exists_obj_eq_trivialModule (V : Type v) [AddCommGroup V] [Module (RatFunc k) V] :
    ∃ X : G.RepRational k, X.obj = ModuleCat.of (G.rationalForm k)
      (RepModule (Uq.scalarRep V (Uq.trivialHom (genericParameter k) G.latticeDatum))) :=
  (exists_obj_eq_of_iff G k _).mpr ⟨Uq.exists_finite_submodule_trivialModule _ _ V,
    eq_top_iff.mpr (le_iSup_of_le 0 (by rw [map_zero, Uq.weightSpace_zero_trivialModule]))⟩

/-- `Rep_K(G)` is closed under isomorphisms of modules: a module isomorphic to an object is an
object. -/
theorem exists_obj_eq_of_iso (X : G.RepRational k) {Y : ModuleCat.{v} (G.rationalForm k)}
    (e : X.obj ≅ Y) : ∃ X' : G.RepRational k, X'.obj = Y := by
  obtain ⟨hfin, hwt⟩ := X.property
  set f : X.obj ≃ₗ[G.rationalForm k] Y := e.toLinearEquiv with hf
  refine ⟨⟨Y, fun m => ?_, eq_top_iff.mpr fun m _ => ?_⟩, rfl⟩
  · obtain ⟨N, hN, hNfin⟩ := hfin (f.symm m)
    refine ⟨N.map f.toLinearMap, ⟨f.symm m, hN, f.apply_symm_apply m⟩, ?_⟩
    have h1 : Module.Finite (RatFunc k) N := hNfin
    exact Module.Finite.equiv ((f.submoduleMap N).restrictScalars (RatFunc k))
  · have key : ∀ w : X.obj, w ∈ ⨆ x : Λ, rationalForm.weightSpace G k X.obj x →
        f w ∈ ⨆ x : Λ, rationalForm.weightSpace G k Y x := by
      intro w hw
      induction hw using Submodule.iSup_induction' with
      | mem x v hv =>
        refine Submodule.mem_iSup_of_mem x fun μ => ?_
        have h1 : K G k μ • v =
            ((genericParameter k ^ μ x : (RatFunc k)ˣ) : RatFunc k) • v := hv μ
        have h2 : K G k μ • f v =
            ((genericParameter k ^ μ x : (RatFunc k)ˣ) : RatFunc k) • f v := by
          rw [← map_smul, h1]
          exact LinearMap.map_smul_of_tower f.toLinearMap _ v
        exact h2
      | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
      | add v w _ _ hv hw =>
        rw [map_add]
        exact Submodule.add_mem _ hv hw
    have h := key (f.symm m) (by rw [hwt]; exact Submodule.mem_top)
    rwa [f.apply_symm_apply] at h

/-- The morphisms of `Rep_K(G)` are all the homomorphisms of modules over `U`. -/
theorem hom_bijective (X Y : G.RepRational k) :
    Function.Bijective fun f : X ⟶ Y => (f.hom.hom : X.obj →ₗ[G.rationalForm k] Y.obj) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ (ModuleCat.hom_ext h),
    fun g => ⟨ObjectProperty.homMk (ModuleCat.ofHom g), rfl⟩⟩

/-- In an object of `Rep_K(G)` the submodule generated by a vector is finite-dimensional. -/
theorem finite_span_singleton (X : G.RepRational k) (v : X.obj) :
    Module.Finite (RatFunc k)
      ((Submodule.span (G.rationalForm k) {v}).restrictScalars (RatFunc k)) := by
  obtain ⟨N, hN, hNfin⟩ := X.property.1 v
  have hle : (Submodule.span (G.rationalForm k) {v}).restrictScalars (RatFunc k) ≤
      N.restrictScalars (RatFunc k) := fun w hw =>
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hN) : _ ≤ N) hw
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- An object of `Rep_K(G)` is the direct sum of its weight spaces at the elements of the weight
lattice: their sum is the whole module, and they are independent. -/
theorem iSup_weightSpace_and_iSupIndep (X : G.RepRational k) :
    ⨆ x : Λ, rationalForm.weightSpace G k X.obj x = ⊤ ∧
      iSupIndep fun x : Λ => rationalForm.weightSpace G k X.obj x := by
  let _ : Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) X.obj := X.obj.isModule
  have _ : IsScalarTower (RatFunc k) (Uq (RatFunc k) (genericParameter k) G.latticeDatum) X.obj :=
    isScalarTower_of_algebra_moduleCat X.obj
  exact ⟨X.property.2, iSupIndep_weightSpace_eval G (fun _ hn => genericParameter_pow_ne_one k hn)⟩

/-- In an object of `Rep_K(G)` the eigenvalues of the generator `K_μ` of a coweight `μ` are the
powers `t ^ ⟨x, μ⟩` of the variable, `x` in the weight lattice. -/
theorem exists_K_smul_eq (X : G.RepRational k) (μ : Λ →+ ℤ) (c : RatFunc k) (v : X.obj)
    (hv : v ≠ 0) (h : K G k μ • v = c • v) :
    ∃ x : Λ, c = ((genericParameter k ^ μ x : (RatFunc k)ˣ) : RatFunc k) := by
  let _ : Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) X.obj := X.obj.isModule
  have _ : IsScalarTower (RatFunc k) (Uq (RatFunc k) (genericParameter k) G.latticeDatum) X.obj :=
    isScalarTower_of_algebra_moduleCat X.obj
  exact exists_K_eigenvalue_eq G (fun _ hn => genericParameter_pow_ne_one k hn) X.property.2 hv h

/-- When `2 ≠ 0` in `k`, no generator `K_μ` has the eigenvalue `-1` on an object of `Rep_K(G)`:
the one-dimensional modules on which the `K_μ` act by signs are not objects. -/
theorem K_smul_ne_neg (h2 : (2 : k) ≠ 0) (X : G.RepRational k) (μ : Λ →+ ℤ) (v : X.obj)
    (hv : v ≠ 0) : K G k μ • v ≠ -v := by
  intro h
  obtain ⟨x, hx⟩ := exists_K_smul_eq G k X μ (-1) v hv (by rw [h, neg_one_smul])
  exact neg_one_ne_genericParameter_zpow k h2 _ hx

/-- When `2 ≠ 0` in `k`, the one-dimensional module on which every `E_i` and `F_i` acts by `0`
and `K_μ` by the sign `(-1) ^ s μ`, for an additive map `s` with an odd value, is not an object
of `Rep_K(G)`: it is finite-dimensional, but its weight is not in the weight lattice. -/
theorem not_exists_obj_eq_signModule (h2 : (2 : k) ≠ 0) (s : (Λ →+ ℤ) →+ ℤ) (μ : Λ →+ ℤ)
    (hs : Odd (s μ)) :
    ¬ ∃ X : G.RepRational k, X.obj = ModuleCat.of (G.rationalForm k)
      (RepModule (Uq.scalarRep (RatFunc k)
        (Uq.signHom (genericParameter k) G.latticeDatum s))) := by
  rintro ⟨⟨_, hM⟩, rfl⟩
  refine K_smul_ne_neg G k h2 ⟨_, hM⟩ μ
    (RepModule.of (Uq.scalarRep (RatFunc k) (Uq.signHom (genericParameter k) G.latticeDatum s))
      (1 : RatFunc k))
    ((LinearEquiv.map_ne_zero_iff _).mpr one_ne_zero) ?_
  have h1 := Uq.K_smul_signModule (genericParameter k) G.latticeDatum s μ
    (RepModule.of (Uq.scalarRep (RatFunc k) (Uq.signHom (genericParameter k) G.latticeDatum s))
      (1 : RatFunc k))
  rw [hs.neg_one_zpow, Units.val_neg, Units.val_one, neg_one_smul] at h1
  exact h1

/-- A finite-dimensional module over the presented algebra is an object of `Rep_K(G)` exactly
when it is of type 1. -/
theorem exists_obj_eq_iff_isTypeOne (V : Type v) [AddCommGroup V] [Module (RatFunc k) V]
    [Module (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V]
    [IsScalarTower (RatFunc k) (Uq (RatFunc k) (genericParameter k) G.latticeDatum) V]
    [Module.Finite (RatFunc k) V] :
    (∃ X : G.RepRational k, X.obj = ModuleCat.of (G.rationalForm k) V) ↔
      IsTypeOne (genericParameter k) G.latticeDatum V := by
  rw [exists_obj_eq_of_iff, isTypeOne_iff_iSup_weightSpace_eval]
  exact and_iff_right fun v => ⟨⊤, Submodule.mem_top,
    (Submodule.finite_restrictScalars_top_iff _ _ _).mpr inferInstance⟩

end General

/-! ### Objects of infinite dimension -/

section Infinite

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type uk) [Field k]

/-- `Rep_K(G)` has objects that are not finite-dimensional over `K`: the trivial module on the
space of finitely supported sequences is one. -/
theorem exists_not_finite :
    ∃ X : RepRational.{uk} G k, ¬ Module.Finite (RatFunc k) X.obj := by
  obtain ⟨⟨M, hM⟩, rfl⟩ := exists_obj_eq_trivialModule G k (ℕ →₀ RatFunc k)
  refine ⟨⟨_, hM⟩, fun h => ?_⟩
  exact Uq.not_finite_trivialModule_finsupp (genericParameter k) G.latticeDatum
    ((Module.finite_restrictScalars_iff (RatFunc k)
      (Uq (RatFunc k) (genericParameter k) G.latticeDatum)
      (RepModule (Uq.scalarRep (ℕ →₀ RatFunc k)
        (Uq.trivialHom (genericParameter k) G.latticeDatum)))).mp h)

end Infinite

/-! ### Rank one -/

section RankOne

variable {I : Type uI} [Fintype I] [Unique I] {Λ : Type uΛ} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type uk) [Field k]

/-- In rank one the simple module of a dominant highest weight `x` in the weight lattice, with
`⟨x, α^∨⟩ = n`, is an object of `Rep_K(G)`, of dimension `n + 1`. -/
theorem exists_obj_eq_simpleModule (x : Λ) (n : ℕ) (hx : G.coroot default x = n) :
    ∃ X : G.RepRational k,
      X.obj = ModuleCat.of (G.rationalForm k)
        (SimpleModule (genericParameter k) G.latticeDatum (AddMonoidHom.eval x)) ∧
      Module.finrank (RatFunc k) X.obj = n + 1 := by
  obtain ⟨X, hX⟩ := (exists_obj_eq_of_iff G k
    (SimpleModule (genericParameter k) G.latticeDatum (AddMonoidHom.eval x))).mpr
    ⟨fun v => ⟨⊤, Submodule.mem_top, (Submodule.finite_restrictScalars_top_iff _ _ _).mpr
      (finite_simpleModule_of_unique G (fun _ hn => genericParameter_pow_ne_one k hn) hx)⟩,
      iSup_weightSpace_eval_simpleModule G _ x⟩
  refine ⟨X, hX, ?_⟩
  rw [hX]
  exact (Module.finrank_restrictScalars (RatFunc k)
    (Uq (RatFunc k) (genericParameter k) G.latticeDatum)
    (SimpleModule (genericParameter k) G.latticeDatum (AddMonoidHom.eval x))).trans
    (finrank_simpleModule_of_unique G (fun _ hn => genericParameter_pow_ne_one k hn) hx)

/-- In rank one the Verma module of a highest weight in the weight lattice is not an object of
`Rep_K(G)`: it is spanned by weight vectors, but its generator lies in no finite-dimensional
submodule. -/
theorem not_exists_obj_eq_vermaModule (x : Λ) :
    ¬ ∃ X : G.RepRational k, X.obj = ModuleCat.of (G.rationalForm k)
      (VermaModuleB (genericParameter k) G.latticeDatum (AddMonoidHom.eval x)) := by
  rw [exists_obj_eq_of_iff]
  rintro ⟨h, -⟩
  obtain ⟨N, hN, hfin⟩ := h (vermaVac _ _ _)
  exact VermaModuleB.not_finite_restrictScalars_of_vermaVac_mem _ _ _ hN hfin

/-- In rank one every dominant weight `x` of the weight lattice is a weight of an object of
`Rep_K(G)`: some object has a nonzero vector of weight `x`. -/
theorem exists_mem_weightSpace (x : Λ) (n : ℕ) (hx : G.coroot default x = n) :
    ∃ (X : RepRational.{max uI uΛ uk} G k) (v : X.obj),
      v ≠ 0 ∧ v ∈ rationalForm.weightSpace G k X.obj x :=
  ⟨⟨ModuleCat.of (G.rationalForm k)
      (SimpleModule (genericParameter k) G.latticeDatum (AddMonoidHom.eval x)),
    (isRepRational_of_iff G k _).mpr
      ⟨fun _ => ⟨⊤, Submodule.mem_top, (Submodule.finite_restrictScalars_top_iff _ _ _).mpr
        (finite_simpleModule_of_unique G (fun _ hn => genericParameter_pow_ne_one k hn) hx)⟩,
        iSup_weightSpace_eval_simpleModule G _ x⟩⟩,
    simpleVac _ _ _,
    simpleVac_ne_zero_of_unique G (fun _ hn => genericParameter_pow_ne_one k hn) hx,
    fun μ => (K_smul_simpleVac _ _ _ μ).trans
      (algebraMap_smul (Uq (RatFunc k) (genericParameter k) G.latticeDatum) _ _).symm⟩

end RankOne

/-! ### `SL₂`, `PGL₂` and `GL₂` -/

section Examples

variable (k : Type uk) [Field k]

/-- `SL₂`: the simple module whose highest weight is the fundamental weight `1` is an object of
`Rep_K(SL₂)`, of dimension `2`. -/
theorem sl2_exists_obj_eq_simpleModule_one :
    ∃ X : sl2.RepRational k,
      X.obj = ModuleCat.of (sl2.rationalForm k)
        (SimpleModule (genericParameter k) sl2.latticeDatum (AddMonoidHom.eval 1)) ∧
      Module.finrank (RatFunc k) X.obj = 2 :=
  exists_obj_eq_simpleModule sl2 k 1 1 rfl

/-- `SL₂`: the variable `t` is an eigenvalue of `K_(α^∨)` on an object of `Rep_K(SL₂)`: the
fundamental weight is a weight of `SL₂`. -/
theorem sl2_exists_K_smul_eq :
    ∃ (X : RepRational.{uk} sl2 k) (v : X.obj),
      v ≠ 0 ∧ K sl2 k (sl2.coroot 0) • v = (RatFunc.X : RatFunc k) • v := by
  obtain ⟨X, v, hv, h⟩ := exists_mem_weightSpace sl2 k 1 1 rfl
  refine ⟨X, v, hv, ?_⟩
  have h1 := h (sl2.coroot 0)
  have h2 : AddMonoidHom.eval (1 : ℤ) (sl2.coroot 0) = 1 := rfl
  rw [h2, zpow_one] at h1
  exact h1

/-- `PGL₂`: on an object of `Rep_K(PGL₂)` the eigenvalues of `K_(α^∨)` are even powers of the
variable, since the coroot takes even values on the weight lattice. -/
theorem pgl2_K_coroot_smul (X : pgl2.RepRational k) (c : RatFunc k) (v : X.obj) (hv : v ≠ 0)
    (h : K pgl2 k (pgl2.coroot 0) • v = c • v) :
    ∃ m : ℤ, c = ((genericParameter k ^ (2 * m) : (RatFunc k)ˣ) : RatFunc k) := by
  obtain ⟨x, hx⟩ := exists_K_smul_eq pgl2 k X _ c v hv h
  have h2 : pgl2.coroot 0 x = 2 * x := by
    show x • (2 : ℤ) = 2 * x
    rw [smul_eq_mul, mul_comm]
  rw [h2] at hx
  exact ⟨x, hx⟩

/-- `PGL₂`: the variable `t` is not an eigenvalue of `K_(α^∨)` on an object of `Rep_K(PGL₂)`,
unlike for `SL₂`: the two categories differ. -/
theorem pgl2_not_exists_K_smul_eq :
    ¬ ∃ (X : pgl2.RepRational k) (v : X.obj),
      v ≠ 0 ∧ K pgl2 k (pgl2.coroot 0) • v = (RatFunc.X : RatFunc k) • v := by
  rintro ⟨X, v, hv, h⟩
  obtain ⟨m, hm⟩ := pgl2_K_coroot_smul k X _ v hv h
  have h1 : genericParameter k ^ (2 * m - 1) = 1 := by
    apply Units.ext
    rw [zpow_sub, zpow_one, Units.val_mul, ← hm, Units.val_inv_eq_inv_val, Units.val_one]
    exact mul_inv_cancel₀ RatFunc.X_ne_zero
  have h3 := genericParameter_zpow_eq_one k _ h1
  omega

/-- `PGL₂`: the simple module whose highest weight is the simple root, the generator `1` of the
weight lattice, is an object of `Rep_K(PGL₂)`, of dimension `3`. -/
theorem pgl2_exists_obj_eq_simpleModule_one :
    ∃ X : pgl2.RepRational k,
      X.obj = ModuleCat.of (pgl2.rationalForm k)
        (SimpleModule (genericParameter k) pgl2.latticeDatum (AddMonoidHom.eval 1)) ∧
      Module.finrank (RatFunc k) X.obj = 3 :=
  exists_obj_eq_simpleModule pgl2 k 1 2 rfl

/-- `GL₂`: the simple modules of highest weights `(1, 0)` and `(1, 1)`, the vector
representation and the determinant, are objects of `Rep_K(GL₂)`, of dimensions `2` and `1`. -/
theorem gl2_exists_obj_eq_simpleModule :
    (∃ X : gl2.RepRational k,
      X.obj = ModuleCat.of (gl2.rationalForm k)
        (SimpleModule (genericParameter k) gl2.latticeDatum (AddMonoidHom.eval (1, 0))) ∧
      Module.finrank (RatFunc k) X.obj = 2) ∧
    ∃ X : gl2.RepRational k,
      X.obj = ModuleCat.of (gl2.rationalForm k)
        (SimpleModule (genericParameter k) gl2.latticeDatum (AddMonoidHom.eval (1, 1))) ∧
      Module.finrank (RatFunc k) X.obj = 1 :=
  ⟨exists_obj_eq_simpleModule gl2 k (1, 0) 1 rfl, exists_obj_eq_simpleModule gl2 k (1, 1) 0 rfl⟩

/-- A torus with weight lattice `ℤ`: the two-dimensional module on which `K_μ` acts as the
unipotent matrix `!![1, μ 1; 0, 1]` is not an object of `Rep_K`.  It is finite-dimensional and
the only eigenvalue of the `K_μ` is `1 = t ^ ⟨0, μ⟩`, but it is not the sum of its weight
spaces: the torus part does not act semisimply. -/
theorem torus_not_exists_obj_eq_jordanRep :
    ¬ ∃ X : (torus ℤ).RepRational k, X.obj = ModuleCat.of ((torus ℤ).rationalForm k)
      (RepModule (columnRep (jordanRep (RatFunc k) (genericParameter k)))) := by
  rw [exists_obj_eq_of_iff]
  rintro ⟨-, h⟩
  exact iSup_weightSpace_eval_jordanRep_ne_top _ _ h

end Examples

/-! ### Complex coefficients, the case of the source -/

section Complex

/-- Over `ℂ(t)` the two-dimensional simple module of `SL₂` is an object of `Rep_K(SL₂)`. -/
theorem sl2_complex_exists_obj_eq_simpleModule_one :
    ∃ X : sl2.RepRational ℂ,
      X.obj = ModuleCat.of (sl2.rationalForm ℂ)
        (SimpleModule (genericParameter ℂ) sl2.latticeDatum (AddMonoidHom.eval 1)) ∧
      Module.finrank (RatFunc ℂ) X.obj = 2 :=
  sl2_exists_obj_eq_simpleModule_one ℂ

/-- Over `ℂ(t)` the Verma module of `SL₂` of highest weight `0` is not an object of
`Rep_K(SL₂)`: it is not locally finite-dimensional. -/
theorem sl2_complex_not_exists_obj_eq_vermaModule :
    ¬ ∃ X : sl2.RepRational ℂ, X.obj = ModuleCat.of (sl2.rationalForm ℂ)
      (VermaModuleB (genericParameter ℂ) sl2.latticeDatum (AddMonoidHom.eval 0)) :=
  not_exists_obj_eq_vermaModule sl2 ℂ 0

/-- Over `ℂ(t)` the variable `t` is an eigenvalue of `K_(α^∨)` on an object of `Rep_K(SL₂)`:
the fundamental weight, which is not in the root lattice, is a weight of `SL₂`. -/
theorem sl2_complex_exists_K_smul_eq :
    ∃ (X : RepRational.{0} sl2 ℂ) (v : X.obj),
      v ≠ 0 ∧ K sl2 ℂ (sl2.coroot 0) • v = (RatFunc.X : RatFunc ℂ) • v :=
  sl2_exists_K_smul_eq ℂ

/-- Over `ℂ(t)` the generator `K_(α^∨)` of `SL₂` does not have the eigenvalue `-1` on an object
of `Rep_K(SL₂)`: the sign is not a weight of the weight lattice. -/
theorem sl2_complex_K_smul_ne_neg :
    ¬ ∃ (X : RepRational.{0} sl2 ℂ) (v : X.obj), v ≠ 0 ∧ K sl2 ℂ (sl2.coroot 0) • v = -v :=
  fun ⟨X, v, hv, h⟩ => K_smul_ne_neg sl2 ℂ two_ne_zero X _ v hv h

/-- Over `ℂ(t)` the category `Rep_K(SL₂)` has an object that is not finite-dimensional: the
modules are asked to be locally finite-dimensional only. -/
theorem sl2_complex_exists_not_finite :
    ∃ X : RepRational.{0} sl2 ℂ, ¬ Module.Finite (RatFunc ℂ) X.obj :=
  exists_not_finite sl2 ℂ

/-- Over `ℂ(t)` the two-dimensional module of the torus with weight lattice `ℤ` on which `K_μ`
acts as the unipotent matrix `!![1, μ 1; 0, 1]` is not an object of `Rep_K`: its only weight is
`0`, but the torus part does not act semisimply. -/
theorem torus_complex_not_exists_obj_eq_jordanRep :
    ¬ ∃ X : (torus ℤ).RepRational ℂ, X.obj = ModuleCat.of ((torus ℤ).rationalForm ℂ)
      (RepModule (columnRep (jordanRep (RatFunc ℂ) (genericParameter ℂ)))) :=
  torus_not_exists_obj_eq_jordanRep ℂ

end Complex

end QuantumGroup.ReductiveDatum.RepRationalSanity
