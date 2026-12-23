import Canon.RepresentationTheory.FiniteReductive.Frobenius
import Mathlib.GroupTheory.NoncommCoprod

noncomputable section

open Multiplicative

variable {G G' : Type*} [Group G] [Group G']

/-- `i : G → G̃` is regular on `k`-points: injective, `Z(G̃)` divisible (connected),
`G̃ = i(G) Z(G̃)`.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-con-regular-embedding. -/
def MonoidHom.IsRegularEmbedding (i : G →* G') : Prop :=
  Function.Injective i ∧
    (∀ z ∈ Subgroup.center G', ∀ n : ℕ, n ≠ 0 → ∃ y ∈ Subgroup.center G', y ^ n = z) ∧
    ∀ x : G', ∃ g : G, ∃ z ∈ Subgroup.center G', x = i g * z

namespace HopfAlgebra

variable {k : Type*} [Field k] {H H' : Type*} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H']

/-- The group homomorphism `G(R) → G̃(R)`, `g ↦ g ∘ ψ`, of a bialgebra map `ψ : k[G̃] → k[G]`.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-con-regular-embedding. -/
def pointsComap (ψ : H' →ₐc[k] H) (R : Type*) [CommRing R] [Algebra k R] :
    Points k H R →* Points k H' R :=
  Units.map
    { toFun := fun f => WithConv.toConv (f.ofConv.comp (ψ : H' →ₐ[k] H))
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun x => by
        simp only [AlgHom.coe_comp, BialgHom.coe_toAlgHom, Function.comp_apply,
          AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply])
      map_mul' := fun f g => by rw [AlgHom.convMul_comp_bialgHom_distrib] }

/-- A regular embedding `G ≤ G̃`: `G̃` connected reductive over `F_q` with Frobenius `F̃`
extending `F` (`ψ ∘ F̃^* = F^* ∘ ψ`), `ψ` surjective (closed embedding), regular on `k`-points.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-con-regular-embedding. -/
structure RegularEmbedding (k : Type*) [Field k] [IsAlgClosed k] (H H' : Type*) [CommRing H]
    [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H'] (ι X Y ι' X' Y' : Type*) [Finite ι]
    [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y] [Finite ι']
    [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y'] where
  /-- `(G, F)`. -/
  source : ReductiveGroupWithFrobenius k H ι X Y
  /-- `(G̃, F̃)`. -/
  target : ReductiveGroupWithFrobenius k H' ι' X' Y'
  /-- The comorphism `k[G̃] → k[G]` of `G ↪ G̃`. -/
  comorphism : H' →ₐc[k] H
  /-- `ψ` is surjective: `G → G̃` is a closed embedding. -/
  surjective : Function.Surjective comorphism
  /-- `F̃` extends `F`: `ψ ∘ F̃^* = F^* ∘ ψ`. -/
  frobenius_comp : (comorphism : H' →ₐ[k] H).comp (target.frobenius : H' →ₐ[k] H') =
    (source.frobenius : H →ₐ[k] H).comp (comorphism : H' →ₐ[k] H)
  /-- The induced map `G(k) → G̃(k)` is regular: `Z(G̃)` connected, `G̃ = G Z(G̃)`. -/
  isRegular : (pointsComap comorphism k).IsRegularEmbedding

end HopfAlgebra

section CentralProduct

variable (G) {Z : Type*} [CommGroup Z] (ι : Subgroup.center G →* Z)

/-- `{(c, ι(c)⁻¹) | c ∈ Z(G)}`, the kernel of `G × Z → G ×_{Z(G)} Z`.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
def centralProductKernel : Subgroup (G × Z) := ((Subgroup.center G).subtype.prod ι⁻¹).range

/-- The antidiagonal of `Z(G)` is central, hence normal.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
instance centralProductKernel.normal : (centralProductKernel G ι).Normal where
  conj_mem := by
    rintro _ ⟨c, rfl⟩ g
    refine ⟨c, Prod.ext ?_ ?_⟩
    · change (c : G) = g.1 * c * g.1⁻¹
      rw [Subgroup.mem_center_iff.mp c.2 g.1, mul_inv_cancel_right]
    · change (ι c)⁻¹ = g.2 * (ι c)⁻¹ * g.2⁻¹
      rw [mul_comm g.2, mul_inv_cancel_right]

/-- The central product `G̃ = G ×_{Z(G)} Z = (G × Z)/{(c, ι(c)⁻¹)}` (`Z ≅ (k^×)^r` a torus).
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
abbrev CentralProduct := (G × Z) ⧸ centralProductKernel G ι

variable {G}

/-- The regular embedding `G → G ×_{Z(G)} Z`, `g ↦ [(g, 1)]`.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
def CentralProduct.inl : G →* CentralProduct G ι := (QuotientGroup.mk' _).comp (MonoidHom.inl G Z)

/-- The torus `Z → G ×_{Z(G)} Z`, `x ↦ [(1, x)]`.
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-regular-embedding-simply-connected-group-group-connected-cen. -/
def CentralProduct.inr : Z →* CentralProduct G ι := (QuotientGroup.mk' _).comp (MonoidHom.inr G Z)

/-- The extension `(g, x) ↦ (σ g, τ x)` to `G ×_{Z(G)} Z` of `σ` on `G` and `τ` on `Z` agreeing on
`Z(G)` (`F_0`: `τ x = x^p`; `γ`: `τ x = x` or `x⁻¹`).
See more: malle-spath-odd-degree, §2.B, unnumbered.
Catalogue: rt-con-extension-f-0-g. -/
def CentralProduct.map (σ : G →* G) (τ : Z →* Z)
    (h : ∀ c : Subgroup.center G, ∃ c' : Subgroup.center G, (c' : G) = σ c ∧ ι c' = τ (ι c)) :
    CentralProduct G ι →* CentralProduct G ι :=
  QuotientGroup.map _ _ (σ.prodMap τ) (by
    rintro _ ⟨c, rfl⟩
    obtain ⟨c', h₁, h₂⟩ := h c
    exact ⟨c', Prod.ext h₁ (by change (ι c')⁻¹ = τ (ι c)⁻¹; rw [h₂, map_inv])⟩)

end CentralProduct

namespace MonoidHom

/-- The cofixed points `A_F = A/[A, F]`, `[A, F] = {a⁻¹ F(a)}`; `Z(G̃)_F` for `A = Z(G̃)`.
See more: cabanes-spath-mckay, Notation 2.14.
Catalogue: rt-not-diagonal-automorphisms-finite-group-lie-type. -/
abbrev cofixedPoints {A : Type*} [CommGroup A] (F : A →* A) := A ⧸ (F / MonoidHom.id A).range

/-- The diagonal automorphisms of `G^F`: generated by those induced by conjugation by `G̃^{F̃}`.
See more: cabanes-spath-mckay, Notation 2.14.
Catalogue: rt-not-diagonal-automorphisms-finite-group-lie-type. -/
def diagonalAutomorphisms (i : G →* G') (F : G →* G) (F' : G' →* G') :
    Subgroup (MulAut (F.eqLocus (MonoidHom.id G))) :=
  Subgroup.closure {σ | ∃ x : G', F' x = x ∧ ∀ g, i (σ g : G) = x * i (g : G) * x⁻¹}

/-- `L⁻¹(Z) = {g | g⁻¹ F(g) ∈ Z}` for central `Z`, a subgroup containing `G^F = L⁻¹(1)`.
See more: cabanes-spath-mckay, Notation 2.15.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
def langPreimage (F : G →* G) (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) : Subgroup G where
  carrier := {g | F.langMap g ∈ Z}
  one_mem' := by simp only [langMap, Set.mem_ofPred_eq, inv_one, map_one, mul_one, Z.one_mem]
  mul_mem' {a b} ha hb := by
    have hc := Subgroup.mem_center_iff.mp (hZ ha) b⁻¹
    simp only [Set.mem_ofPred_eq, langMap, map_mul, mul_inv_rev] at ha hb hc ⊢
    rw [show b⁻¹ * a⁻¹ * (F a * F b) = b⁻¹ * (a⁻¹ * F a) * F b by simp only [mul_assoc], hc,
      mul_assoc]
    exact Z.mul_mem ha hb
  inv_mem' {a} ha := by
    have h := Z.inv_mem ha
    have hc := Subgroup.mem_center_iff.mp (hZ h) a
    simp only [langMap, mul_inv_rev, inv_inv] at h hc
    change a⁻¹⁻¹ * F a⁻¹ ∈ Z
    rwa [map_inv, inv_inv, mul_right_cancel (a := a * (F a)⁻¹) (b := a) (c := (F a)⁻¹ * a)
      (by simpa only [mul_assoc] using hc)]

/-- The overgroup `G♭ = L⁻¹(Z(G)) = N_G(G^F)` inducing all diagonal automorphisms of `G^F`.
See more: cabanes-spath-mckay, Notation 2.15.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
def diagonalOvergroup (F : G →* G) : Subgroup G := F.langPreimage (Subgroup.center G) le_rfl

/-- The centralizer `C_{Aut(G)}(F) = {σ | σ F = F σ}`.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-group-e-induced-automorphisms. -/
def commutingAut (F : G →* G) : Subgroup (MulAut G) where
  carrier := {σ | ∀ g, σ (F g) = F (σ g)}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ g := by simp only [MulAut.mul_apply, hτ g, hσ (τ g)]
  inv_mem' {σ} hσ g := σ.injective <| by
    rw [show ∀ g, σ (F g) = F (σ g) from hσ]
    simp only [MulAut.inv_apply, MulEquiv.apply_symm_apply]

/-- Restriction `C_{Aut(G)}(F) → Aut(G^F)`.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-group-e-induced-automorphisms. -/
def restrictFixed (F : G →* G) : F.commutingAut →* MulAut (F.eqLocus (MonoidHom.id G)) where
  toFun σ :=
    { toFun := fun g => ⟨σ.1 g, (σ.2 g).symm.trans (congrArg σ.1 g.2)⟩
      invFun := fun g => ⟨(σ⁻¹).1 g, ((σ⁻¹).2 g).symm.trans (congrArg (σ⁻¹).1 g.2)⟩
      left_inv := fun g => Subtype.ext (σ.1.symm_apply_apply g)
      right_inv := fun g => Subtype.ext (σ.1.apply_symm_apply g)
      map_mul' := fun g h => Subtype.ext (map_mul σ.1 (g : G) h) }
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

/-- Restriction `C_{Aut(G)}(F) → Aut(G♭)`: `C_{Aut(G)}(F)` stabilises `G♭` since `Z(G)` is
characteristic (`L(σ g) = σ(L g)`).
See more: cabanes-spath-mckay, Notation 2.15.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
def restrictDiagonalOvergroup (F : G →* G) : F.commutingAut →* MulAut F.diagonalOvergroup :=
  have hmem (σ : F.commutingAut) {g : G} (hg : g ∈ F.diagonalOvergroup) :
      σ.1 g ∈ F.diagonalOvergroup := by
    change (σ.1 g)⁻¹ * F (σ.1 g) ∈ Subgroup.center G
    change g⁻¹ * F g ∈ Subgroup.center G at hg
    rw [← σ.2 g, ← map_inv, ← map_mul]
    refine Subgroup.mem_center_iff.mpr fun h => ?_
    obtain ⟨h, rfl⟩ := σ.1.surjective h
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hg h]
  { toFun σ :=
      { toFun := fun g => ⟨σ.1 g, hmem σ g.2⟩
        invFun := fun g => ⟨(σ⁻¹).1 g, hmem σ⁻¹ g.2⟩
        left_inv := fun g => Subtype.ext (σ.1.symm_apply_apply g)
        right_inv := fun g => Subtype.ext (σ.1.apply_symm_apply g)
        map_mul' := fun g h => Subtype.ext (map_mul σ.1 (g : G) h) }
    map_one' := MulEquiv.ext fun _ => rfl
    map_mul' _ _ := MulEquiv.ext fun _ => rfl }

end MonoidHom

namespace ChevalleyGroup

/-- `(α'_1, α'_2, α'_3, …, α'_l) = (α_2, α_1, α_3, …, α_l)`, the simple roots of `D_l` permuted.
See more: cabanes-spath-mckay, Lemma 2.23 (statement).
Catalogue: rt-def-graph-automorphism-type-d. -/
def swappedSimpleRootD (l : ℕ) (i : Fin l) : Fin l → ℤ :=
  if (i : ℕ) = 0 then unitVec l 1 - unitVec l 0
  else if (i : ℕ) = 1 then unitVec l 0 + unitVec l 1 else simpleRootD l i

namespace System

variable {F : Type*} [Field F] {l : ℕ} {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
  (S : System F Φ Δ G)

/-- `σ` is a graph automorphism: `x_{εδ}(t) ↦ x_{εδ'}(t)` for a Dynkin symmetry `δ ↦ δ'` of `Δ`
(`Δ_i ↦ Δ_{π i}` extends to an automorphism of `Φ`: `∑ c_i Δ_i ∈ Φ ↔ ∑ c_i Δ_{π i} ∈ Φ`).
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
def IsGraphAutomorphism (σ : MulAut G) : Prop :=
  ∃ π : Equiv.Perm (Fin l), (∀ c : Fin l → ℤ, ∑ i, c i • Δ i ∈ Φ ↔ ∑ i, c i • Δ (π i) ∈ Φ) ∧
    ∀ i (ε : ℤˣ) (t : F), σ (S.x ((ε : ℤ) • Δ i) (ofAdd t)) = S.x ((ε : ℤ) • Δ (π i)) (ofAdd t)

/-- `E(G) ≤ Aut(G)`, generated by `F_p` and the graph automorphisms.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-group-e-graph-field-automorphisms. -/
def fieldGraphAut : Subgroup (MulAut G) :=
  Subgroup.closure ({σ | S.IsStandardFrobenius σ.toMonoidHom} ∪ {σ | S.IsGraphAutomorphism σ})

/-- `E(G^F) ≤ Aut(G^F)`: the restriction to `G^F` of `C_{E(G)}(F)`.
See more: cabanes-spath-mckay, §2.C, unnumbered, p. 13, prose.
Catalogue: rt-def-group-e-induced-automorphisms. -/
def fieldGraphAutFixed (Fr : G →* G) : Subgroup (MulAut (Fr.eqLocus (MonoidHom.id G))) :=
  (S.fieldGraphAut.subgroupOf Fr.commutingAut).map Fr.restrictFixed

/-- `E(G♭) ≤ Aut(G♭)`: the restriction to `G♭` of `C_{E(G)}(F)`.
See more: cabanes-spath-mckay, Notation 2.15.
Catalogue: rt-not-overgroup-g-diagonal-automorphisms. -/
def fieldGraphAutOvergroup (Fr : G →* G) : Subgroup (MulAut Fr.diagonalOvergroup) :=
  (S.fieldGraphAut.subgroupOf Fr.commutingAut).map Fr.restrictDiagonalOvergroup

/-- The subgroup `D` of `MulAut G` generated by the standard Frobenius (field) automorphisms
and the graph automorphisms commuting with `Fr`. The source describes `D` in terms of
`F_0 = F_p` and `F`.
See more: malle-spath-odd-degree, §2.B, unnumbered (citing [GLS, Thm. 2.5.1]).
Catalogue: rt-con-full-automorphism-group-finite-group-lie-type. -/
def fieldGraphCommutingAut (Fr : G →* G) : Subgroup (MulAut G) :=
  Subgroup.closure ({σ | S.IsStandardFrobenius σ.toMonoidHom} ∪
    {σ | S.IsGraphAutomorphism σ ∧ σ ∈ Fr.commutingAut})

variable (S : System F (rootsB l) (simpleRootB l) G)

/-- `γ_i(x) = x^{n°_i} = n°_i⁻¹ x n°_i`, `n°_1 = n_{e_1}(ϖ)`, `n°_2 = n_{e_l}(ϖ)` (index `0, 1`).
See more: cabanes-spath-mckay, §5.A, unnumbered (paragraph after Lemma 5.2).
Catalogue: rt-con-graph-type-automorphisms-1-2-g-g. -/
def graphTypeAut (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (i : Fin 2) : MulAut G :=
  MulAut.conj (weylElt S.x (unitVec l (if i = 0 then 0 else l - 1)) ϖ)⁻¹

/-- `γ` is the graph automorphism of `G = D_{l,sc}`: `x_{εα_i}(t) ↦ x_{εα'_i}(t)`.
See more: cabanes-spath-mckay, Lemma 2.23 (statement).
Catalogue: rt-def-graph-automorphism-type-d. -/
def IsTypeDGraphAut (γ : MulAut S.typeDSubgroup) : Prop :=
  ∀ (g : S.typeDSubgroup) (i : Fin l) (ε : ℤˣ) (t : F),
    (g : G) = S.x ((ε : ℤ) • simpleRootD l i) (ofAdd t) →
      (γ g : G) = S.x ((ε : ℤ) • swappedSimpleRootD l i) (ofAdd t)

end System
end ChevalleyGroup

namespace MulAut

variable {X : Type*} [Group X]

/-- `E = C_{2em} × E_1`, the first factor realised as `⟨F_0⟩` on `X = G̃^{F_0^{2em}}`.
See more: malle-spath-odd-degree, Notation 3.3.
Catalogue: rt-not-automorphism-group-e-elements-e-f-0-f. -/
abbrev FieldGraphGroup (F₀ : MulAut X) (E₁ : Subgroup (MulAut X)) := Subgroup.zpowers F₀ × E₁

/-- The action `(F_0^a, γ) ↦ F_0^a γ` of `E` on `X` (graph automorphisms commute with `F_0`).
See more: malle-spath-odd-degree, Notation 3.3.
Catalogue: rt-not-automorphism-group-e-elements-e-f-0-f. -/
def fieldGraphAction (F₀ : MulAut X) (E₁ : Subgroup (MulAut X))
    (hc : ∀ γ ∈ E₁, Commute F₀ γ) : FieldGraphGroup F₀ E₁ →* MulAut X :=
  (Subgroup.zpowers F₀).subtype.noncommCoprod E₁.subtype fun a γ => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp a.2
    change Commute (a : MulAut X) γ
    rw [← hn]
    exact (hc γ γ.2).zpow_left n

/-- `F̂ = F̂_0^m γ̂ ∈ E` for `F = F_0^m γ`, `F̂_0 = (F_0, 1)`, `γ̂ = (1, γ)`.
See more: malle-spath-odd-degree, Notation 3.3.
Catalogue: rt-not-automorphism-group-e-elements-e-f-0-f. -/
def fieldGraphFrobenius (F₀ : MulAut X) (E₁ : Subgroup (MulAut X)) (m : ℕ) (γ : E₁) :
    FieldGraphGroup F₀ E₁ := (⟨F₀, Subgroup.mem_zpowers F₀⟩ ^ m, γ)

end MulAut
