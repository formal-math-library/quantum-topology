import Canon.RepresentationTheory.Modular.Demazure.Operator
import Canon.RepresentationTheory.Soergel.Bimodule.Standard
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Logic.Relation

open TensorProduct

universe u

/-- A moment graph `(V, E, α, ≤)` over `Y`; an edge runs from its smaller to its larger end.
See more: [F], Definition 2.1.
Catalogue: rt-def-moment-graph. -/
structure MomentGraph (Y V E : Type*) [AddCommGroup Y] where
  order : PartialOrder V
  src : E → V
  tgt : E → V
  lt_tgt : ∀ e, order.lt (src e) (tgt e)
  label : E → Y
  label_ne_zero : ∀ e, label e ≠ 0

namespace MomentGraph

variable {Y V E : Type*} [AddCommGroup Y] (G : MomentGraph Y V E)

/-- `(K, I)` is GKM: `α(E) ∉ K α(E')` in `K ⊗ Y` for `E : x — y`, `E' : x — y'` in `I`, `y ≠ y'`.
See more: [F], Definition 2.3.
Catalogue: rt-def-gkm-condition. -/
def IsGKMPair (K : Type*) [Field K] (I : Set V) : Prop :=
  ∀ (e e' : E) (x y y' : V), x ∈ I → y ∈ I → y' ∈ I → y ≠ y' →
    s(G.src e, G.tgt e) = s(x, y) → s(G.src e', G.tgt e') = s(x, y') →
    (1 : K) ⊗ₜ[ℤ] G.label e ∉ K ∙ ((1 : K) ⊗ₜ[ℤ] G.label e')

/-- `(K, w)` is a GKM-pair if `(K, {≤ w})` is.
See more: [F], Definition 2.3.
Catalogue: rt-def-gkm-condition. -/
def IsGKMPairAt (K : Type*) [Field K] (w : V) : Prop := G.IsGKMPair K {v | G.order.le v w}

variable (T : Type*) [CommRing T]

local notation "S" => SymmetricAlgebra T (T ⊗[ℤ] Y)

/-- The label `α(E)` as `1 ⊗ α(E) ∈ S = Sym_T(T ⊗_ℤ Y)`.
See more: [F], §3.1, unnumbered.
Catalogue: rt-def-structure-algebra. -/
def labelSym (e : E) : S := SymmetricAlgebra.ι T _ (1 ⊗ₜ G.label e)

/-- The local structure algebra `Z(I) = {(z_x) ∈ ∏_{x ∈ I} S | α(E) ∣ z_x - z_y, E : x — y}`.
See more: [F], §3.1, unnumbered.
Catalogue: rt-def-local-structure-algebra. -/
def localStructureAlgebra (I : Set V) : Subalgebra S (I → S) where
  carrier := {z | ∀ e (hs : G.src e ∈ I) (ht : G.tgt e ∈ I),
    G.labelSym T e ∣ z ⟨_, hs⟩ - z ⟨_, ht⟩}
  mul_mem' {a b} ha hb e hs ht := by
    have := dvd_add (dvd_mul_of_dvd_right (hb e hs ht) (a ⟨_, hs⟩))
      (dvd_mul_of_dvd_left (ha e hs ht) (b ⟨_, ht⟩))
    simpa only [Pi.mul_apply, mul_sub, sub_mul, sub_add_sub_cancel] using this
  add_mem' {a b} ha hb e hs ht := by
    simpa only [Pi.add_apply, add_sub_add_comm] using dvd_add (ha e hs ht) (hb e hs ht)
  algebraMap_mem' r e hs ht := by simp

/-- The structure algebra `Z = Z(V)` (on `Ĝ`: `[F]`'s `Z` for `T = K`, `Z_T` for a base ring).
See more: [F], §3.1, unnumbered.
See more: [F], §6, unnumbered.
Catalogue: rt-def-structure-algebra, rt-con-structure-algebra-z-t-base-ring-t-action-i-s-t. -/
abbrev structureAlgebra : Subalgebra S (↥(Set.univ : Set V) → S) :=
  G.localStructureAlgebra T Set.univ

/-- The restriction `Z(I) → Z(J)` for `J ⊆ I`.
See more: [F], §3.1, unnumbered.
Catalogue: rt-def-local-structure-algebra. -/
def restrictLocal {I J : Set V} (h : J ⊆ I) :
    G.localStructureAlgebra T I →ₐ[S] G.localStructureAlgebra T J :=
  AlgHom.codRestrict
    { toFun := fun (z : G.localStructureAlgebra T I) (j : J) => z.1 ⟨j, h j.2⟩,
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl } _
    fun z e hs ht => z.2 e (h hs) (h ht)

/-- The degree-`n` piece `Z(I) ∩ ∏_{x ∈ I} S{n}` (`Y` in degree two).
See more: [F], §3.1, unnumbered.
Catalogue: rt-def-local-structure-algebra. -/
def localStructureGraded (I : Set V) (n : ℕ) : Submodule T (I → S) :=
  (G.localStructureAlgebra T I).toSubmodule.restrictScalars T ⊓
    Submodule.pi Set.univ fun _ => SymmetricAlgebra.doubledGrading T (T ⊗[ℤ] Y) n

/-- The action of `Z` on `∏_σ S` through `ev : σ → V`: `z` acts on the `σ`-component by `z_{ev σ}`.
See more: [F], §6, unnumbered.
Catalogue: rt-con-structure-algebra-z-t-base-ring-t-action-i-s-t. -/
def structureAction {σ : Type*} (ev : σ → V) :
    G.structureAlgebra T →ₐ[S] Module.End S (σ → S) :=
  (Algebra.lmul S (σ → S)).comp
    { toFun := fun z i => z.1 ⟨ev i, trivial⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }

/-- `Z^s = {z ∈ Z | z_x = z_{xs} for all x}`, for vertices forming a monoid.
See more: [F], §3.3, unnumbered.
Catalogue: rt-con-sub-s-algebra-z-s. -/
def rightInvariants [Mul V] (s : V) : Subalgebra S (↥(Set.univ : Set V) → S) where
  carrier := {z | z ∈ G.structureAlgebra T ∧ ∀ x, z ⟨x, trivial⟩ = z ⟨x * s, trivial⟩}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun x => congrArg₂ (· * ·) (ha.2 x) (hb.2 x)⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun x => congrArg₂ (· + ·) (ha.2 x) (hb.2 x)⟩
  algebraMap_mem' r := ⟨Subalgebra.algebraMap_mem _ r, fun _ => rfl⟩

/-- A sheaf: `S`-modules `M^x`, `M^E` with `α(E) M^E = 0`, maps `ρ_{x,E} : M^x → M^E` (`x ∈ E`).
As in Definition 2.4 the modules carry no grading. The source takes almost all its `S`-modules to be
graded and its maps to be of degree zero; for a sheaf these gradings are the further datum
`Sheaf.Grading`, which not every sheaf has.
See more: [F], Definition 2.4.
Catalogue: rt-def-sheaf-moment-graph. -/
structure Sheaf where
  stalk : V → ModuleCat.{u} S
  edgeModule : E → ModuleCat.{u} S
  label_smul : ∀ e (m : edgeModule e), G.labelSym T e • m = 0
  restr : ∀ x e, x = G.src e ∨ x = G.tgt e → (stalk x ⟶ edgeModule e)

namespace Sheaf

variable {G T} (F : G.Sheaf T)

/-- A grading of a sheaf: each `M^x` and each `M^E` is a `ℤ`-graded `S`-module, the elements of `Y`
having degree two in `S`, and the maps `ρ_{x,E}` have degree zero.
See more: [F], §2.5, unnumbered.
Catalogue: rt-def-sheaf-moment-graph. -/
structure Grading where
  /-- The homogeneous component `M^x_{n}`. -/
  stalk (x : V) : ℤ → AddSubgroup (F.stalk x)
  /-- The homogeneous component `M^E_{n}`. -/
  edgeModule (e : E) : ℤ → AddSubgroup (F.edgeModule e)
  isInternal_stalk (x : V) : DirectSum.IsInternal (stalk x)
  isInternal_edgeModule (e : E) : DirectSum.IsInternal (edgeModule e)
  gradedSMul_stalk (x : V) :
    SetLike.GradedSMul (SymmetricAlgebra.evenGrading T (T ⊗[ℤ] Y)) (stalk x)
  gradedSMul_edgeModule (e : E) :
    SetLike.GradedSMul (SymmetricAlgebra.evenGrading T (T ⊗[ℤ] Y)) (edgeModule e)
  restr_mem {x : V} {e : E} (h : x = G.src e ∨ x = G.tgt e) {n : ℤ} {m : F.stalk x} :
    m ∈ stalk x n → (F.restr x e h).hom m ∈ edgeModule e n

/-- A grading stays one when its degrees are shifted by `l`. -/
theorem isInternal_shift {M : Type*} [AddCommGroup M] {A : ℤ → AddSubgroup M}
    (hA : DirectSum.IsInternal A) (l : ℤ) : DirectSum.IsInternal fun n => A (l + n) := by
  let e := DirectSum.equivCongrLeft (β := fun n => A n) (Equiv.addLeft l).symm
  have h : (DirectSum.coeAddMonoidHom A).comp e.symm.toAddMonoidHom =
      DirectSum.coeAddMonoidHom fun n => A (l + n) := by
    refine DirectSum.addHom_ext fun k x => ?_
    have hk : e.symm (DirectSum.of (fun n => A (l + n)) k x) =
        DirectSum.of (fun n => A n) (l + k) x :=
      (AddEquiv.symm_apply_eq e).2
        (DirectSum.equivCongrLeft_of (β := fun n => A n) (Equiv.addLeft l).symm k x).symm
    exact ((congrArg _ hk).trans (DirectSum.coeAddMonoidHom_of A _ x)).trans
      (DirectSum.coeAddMonoidHom_of (fun n => A (l + n)) k x).symm
  rw [DirectSum.IsInternal, ← h]
  exact hA.comp e.symm.bijective

variable {F} in
/-- The shifted grading `M{l}`, `M{l}_{n} = M_{l + n}`.
See more: [F], §2.5, unnumbered.
Catalogue: rt-def-sheaf-moment-graph. -/
def Grading.shift (γ : F.Grading) (l : ℤ) : F.Grading where
  stalk x n := γ.stalk x (l + n)
  edgeModule e n := γ.edgeModule e (l + n)
  isInternal_stalk x := isInternal_shift (γ.isInternal_stalk x) l
  isInternal_edgeModule e := isInternal_shift (γ.isInternal_edgeModule e) l
  gradedSMul_stalk x := ⟨fun {i j a m} ha hm => by
    have := (γ.gradedSMul_stalk x).smul_mem ha hm
    rwa [vadd_eq_add, ← add_assoc, add_comm i l, add_assoc] at this⟩
  gradedSMul_edgeModule e := ⟨fun {i j a m} ha hm => by
    have := (γ.gradedSMul_edgeModule e).smul_mem ha hm
    rwa [vadd_eq_add, ← add_assoc, add_comm i l, add_assoc] at this⟩
  restr_mem h _ _ := γ.restr_mem h

/-- `Γ(I, M) = {(m_x) ∈ ∏_{x ∈ I} M^x | ρ_{x,E}(m_x) = ρ_{y,E}(m_y), E : x — y in I}`.
See more: [F], §2.7, unnumbered.
Catalogue: rt-def-global-sections-sheaf. -/
def sections (I : Set V) : Submodule S ((x : I) → F.stalk x) where
  carrier := {m | ∀ e (hs : G.src e ∈ I) (ht : G.tgt e ∈ I),
    (F.restr _ e (Or.inl rfl)).hom (m ⟨_, hs⟩) = (F.restr _ e (Or.inr rfl)).hom (m ⟨_, ht⟩)}
  add_mem' ha hb e hs ht := by simp [ha e hs ht, hb e hs ht]
  zero_mem' e hs ht := by simp
  smul_mem' c m hm e hs ht := by simp [hm e hs ht]

/-- The global sections `Γ(M) = Γ(V, M)`.
See more: [F], §2.7, unnumbered.
Catalogue: rt-def-global-sections-sheaf. -/
abbrev globalSections : Submodule S ((x : (Set.univ : Set V)) → F.stalk x) :=
  F.sections Set.univ

/-- The restriction `Γ(I, M) → Γ(J, M)` for `J ⊆ I`.
See more: [F], §2.7, unnumbered.
Catalogue: rt-def-global-sections-sheaf. -/
def restrictSections {I J : Set V} (h : J ⊆ I) : F.sections I →ₗ[S] F.sections J :=
  LinearMap.codRestrict _ ((LinearMap.pi fun j : J =>
    (LinearMap.proj (⟨j.1, h j.2⟩ : I) : ((x : I) → F.stalk x) →ₗ[S] F.stalk j)) ∘ₗ
    (F.sections I).subtype) fun m e hs ht => m.2 e (h hs) (h ht)

/-- `ρ_{x,δx} = (ρ_{x,E})_E : M^x → ∏_{E ∈ E^{δx}} M^E`, over the edges `E : x → y` (`y > x`).
See more: [F], §2.8, unnumbered.
Catalogue: rt-con-vertex-vertex-extension-data-m-x-x-x. -/
def extensionMap (x : V) : F.stalk x →ₗ[S] (e : {e // G.src e = x}) → F.edgeModule e :=
  LinearMap.pi fun e => (F.restr x e (Or.inl e.2.symm)).hom

/-- `M^{δx}`: the image of `Γ({> x}, M) → ∏_{E : x → y} M^E`, `m ↦ (ρ_{y,E}(m_y))_E`.
See more: [F], §2.8, unnumbered.
Catalogue: rt-con-vertex-vertex-extension-data-m-x-x-x. -/
def extensionImage (x : V) : Submodule S ((e : {e // G.src e = x}) → F.edgeModule e) :=
  LinearMap.range <| LinearMap.pi fun e : {e // G.src e = x} =>
    (F.restr _ e.1 (Or.inr rfl)).hom ∘ₗ
      LinearMap.proj (⟨G.tgt e, by have := G.lt_tgt e.1; rwa [e.2] at this⟩ :
        {y | G.order.lt x y}) ∘ₗ
        (F.sections {y | G.order.lt x y}).subtype

end Sheaf

end MomentGraph

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The linear hyperplane `H_a = ker α^∨` parallel to the affine hyperplane of `a = α + nδ`.
See more: [BM], §2.1, unnumbered.
Catalogue: rt-def-linear-hyperplane-h-associated-affine-root. -/
def linearHyperplane {R : Type*} [CommRing R] [Module R M] [Module R N]
    (P : RootPairing ι R M N) (a : ι × ℤ) : Submodule R M :=
  LinearMap.ker (P.coroot' a.1)

variable (P : RootPairing ι ℤ M N)

/-- The reflection `s_{α,n}` of `X̂ = X × ℤ` in the affine root `α - nδ`, `a = (α, n)`: the
reflection fixing `⟨α, v⟩ = n`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
def affineRootReflection (a : ι × ℤ) : (M × ℤ) ≃ₗ[ℤ] (M × ℤ) :=
  Module.reflection (x := (P.root a.1, -a.2)) (f := P.coroot' a.1 ∘ₗ LinearMap.fst ℤ M ℤ)
    (P.root_coroot_two a.1)

/-- The affine Weyl group `Ŵ ⊂ GL(X̂)` generated by the `s_{α,n}`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
def affineRootWeylGroup : Subgroup ((M × ℤ) ≃ₗ[ℤ] (M × ℤ)) :=
  Subgroup.closure (Set.range P.affineRootReflection)

/-- `s_{α,n}` as an element of `Ŵ`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
def affineRootReflectionElt (a : ι × ℤ) : P.affineRootWeylGroup :=
  ⟨_, Subgroup.subset_closure ⟨a, rfl⟩⟩

variable {P} (b : P.Base)

/-- `α + nδ` is positive: `n > 0`, or `n = 0` and `α ∈ R⁺`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
def Base.IsPosAffine (a : ι × ℤ) : Prop := 0 < a.2 ∨ (a.2 = 0 ∧ b.IsPos a.1)

/-- `ℓ(w)`: the number of positive affine roots `a` with `w⁻¹ a` not positive.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
noncomputable def Base.affineLength [Finite ι] (w : P.affineRootWeylGroup) : ℕ :=
  Nat.card {a : ι × ℤ // b.IsPosAffine a ∧ ¬ ∃ c, b.IsPosAffine c ∧
    ((P.root c.1, c.2) : M × ℤ) = (w⁻¹ : P.affineRootWeylGroup).1 (P.root a.1, a.2)}

/-- The Bruhat covering step `x → s_{α,n} x` with `ℓ(x) < ℓ(s_{α,n} x)`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
def Base.affineBruhatStep [Finite ι] (x y : P.affineRootWeylGroup) : Prop :=
  b.affineLength x < b.affineLength y ∧ ∃ a, y = P.affineRootReflectionElt a * x

/-- The affine Bruhat order on `Ŵ`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
abbrev Base.affineBruhatOrder [Finite ι] : PartialOrder P.affineRootWeylGroup where
  le := Relation.ReflTransGen b.affineBruhatStep
  le_refl _ := .refl
  le_trans _ _ _ := .trans
  le_antisymm x y hxy hyx := by
    have mono : ∀ {u v}, Relation.ReflTransGen b.affineBruhatStep u v →
        b.affineLength u ≤ b.affineLength v := fun h => by
      induction h with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans h.1.le
    rcases hxy.cases_head with h | ⟨c, hc, hcy⟩
    · exact h
    · exact absurd (hc.1.trans_le ((mono hcy).trans (mono hyx))) (lt_irrefl _)

/-- The affine moment graph `Ĝ` over `X̂`: edges `x → s_{α,m} x` (`α - mδ > 0`, `x < s_{α,m} x`),
labelled `α - mδ`.
See more: [F], Definition 2.2.
Catalogue: rt-def-affine-moment-graph. -/
def Base.affineMomentGraph [Finite ι] : MomentGraph (M × ℤ) P.affineRootWeylGroup
    {p : P.affineRootWeylGroup × (ι × ℤ) // b.IsPosAffine (p.2.1, -p.2.2) ∧
      b.affineBruhatOrder.lt p.1 (P.affineRootReflectionElt p.2 * p.1)} where
  order := b.affineBruhatOrder
  src p := p.1.1
  tgt p := P.affineRootReflectionElt p.1.2 * p.1.1
  lt_tgt p := p.2.2
  label p := (P.root p.1.2.1, -p.1.2.2)
  label_ne_zero p h := P.ne_zero p.1.2.1 (by simpa using congrArg Prod.fst h)

end RootPairing
