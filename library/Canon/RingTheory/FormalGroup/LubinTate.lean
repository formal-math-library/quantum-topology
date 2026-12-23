import Canon.RingTheory.FormalGroup.Deformation
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

noncomputable section

universe u v w

open CategoryTheory IsLocalRing

namespace FormalGroup

variable {k : Type u} [Field k] {Γ : FGL k}

section BaseChange

variable {B : Type v} [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
  {C : Type w} [CommRing C] [IsLocalRing C] [IsAdicComplete (maximalIdeal C) C]

/-- Base change `φ^*(G, i) = (φ_*G, φ̄ ∘ i)` of a deformation of `(k, Γ)` along a local ring map
`φ : B → C` of complete local rings, where `φ̄ : B/m_B → C/m_C` is the induced map.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3-4.4, unnumbered.
Catalogue: ht-def-universal-deformation. -/
def Def.baseChange (φ : B →+* C) [IsLocalHom φ] (X : Def Γ B) : Def Γ C where
  G := (FGL.baseChange φ).obj X.G
  i := (ResidueField.map φ).comp X.i
  reduction := by
    change (FGL.baseChange (ResidueField.map φ)).obj ((FGL.baseChange X.i).obj Γ) =
      (FGL.baseChange ((ResidueField.map φ).comp (residue B))).obj X.G
    rw [X.reduction, ResidueField.map_comp_residue]
    rfl

/-- The Galois twist `(G, i) ↦ (G, i ∘ σ)` of a deformation of `(k, Γ)` by a ring automorphism
`σ` of `k` with `σ^*Γ = Γ`; this is the action of `Gal(k/𝔽_p)` on `Def_Γ(B)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.4, unnumbered.
Catalogue: ht-con-galois-action-on-the-universal-deformation-ring. -/
def Def.galoisTwist (σ : k ≃+* k) (hσ : (FGL.baseChange (σ : k →+* k)).obj Γ = Γ)
    (X : Def Γ B) : Def Γ B where
  G := X.G
  i := X.i.comp σ
  reduction := by
    change (FGL.baseChange X.i).obj ((FGL.baseChange (σ : k →+* k)).obj Γ) = _
    rw [hσ]
    exact X.reduction

end BaseChange

/-- A deformation `X = (F, i)` of `(k, Γ)` to a complete local ring `E` is universal if for every
deformation `Y` of `(k, Γ)` to a complete local ring `B` there is a unique local ring map
`φ : E → B` with `φ^*X ≅ Y` in `Def_Γ(B)`, i.e. `φ̄ ∘ i = j` and a `⋆`-isomorphism `φ_*F ≅ G`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3-4.4, unnumbered.
Catalogue: ht-def-universal-deformation. -/
def Def.IsUniversal {E : Type v} [CommRing E] [IsLocalRing E]
    [IsAdicComplete (maximalIdeal E) E] (X : Def Γ E) : Prop :=
  ∀ (B : Type v) [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (Y : Def Γ B),
    ∃! φ : E →+* B, ∃ _ : IsLocalHom φ, Nonempty (X.baseChange φ ⟶ Y)

variable (Γ) in
/-- A universal deformation of `(k, Γ)`: a complete local ring `E = E(k, Γ)` with a universal
deformation `(F, i)` of `(k, Γ)` to `E`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3-4.4, unnumbered.
Catalogue: ht-def-universal-deformation. -/
structure UniversalDeformation where
  /-- The ring `E(k, Γ)`. -/
  E : Type v
  [commRing : CommRing E]
  [isLocalRing : IsLocalRing E]
  [isAdicComplete : IsAdicComplete (maximalIdeal E) E]
  /-- The deformation `(F, i)` of `(k, Γ)` to `E`. -/
  toDef : Def Γ E
  /-- `(F, i)` is universal. -/
  isUniversal : toDef.IsUniversal

attribute [instance] UniversalDeformation.commRing UniversalDeformation.isLocalRing
  UniversalDeformation.isAdicComplete

namespace UniversalDeformation

variable (U : UniversalDeformation.{u, v} Γ) {B : Type v} [CommRing B] [IsLocalRing B]
  [IsAdicComplete (maximalIdeal B) B]

/-- The classifying map `φ : E(k, Γ) → B` of a deformation `Y` of `(k, Γ)` to `B`: the unique
local ring map with `φ^*(F, i) ≅ Y`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3-4.4, unnumbered.
Catalogue: ht-def-universal-deformation. -/
def lift (Y : Def Γ B) : U.E →+* B :=
  (U.isUniversal B Y).exists.choose

/-- The classifying map of a deformation is a local ring map.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.3-4.4, unnumbered.
Catalogue: ht-def-universal-deformation. -/
instance isLocalHom_lift (Y : Def Γ B) : IsLocalHom (U.lift Y) :=
  (U.isUniversal B Y).exists.choose_spec.fst

/-- The action of `σ ∈ Gal(k/𝔽_p)`, `σ^*Γ = Γ`, on `E(k, Γ)`: it classifies the twist `(F, i ∘ σ)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.4, unnumbered.
Catalogue: ht-con-galois-action-on-the-universal-deformation-ring. -/
abbrev galoisAction (σ : k ≃+* k) (hσ : (FGL.baseChange (σ : k →+* k)).obj Γ = Γ) :
    U.E →+* U.E :=
  U.lift (U.toDef.galoisTwist σ hσ)

end UniversalDeformation

variable {p n : ℕ} [Fact p.Prime]

/-- The ring `W(k)[[u₁, …, u_{n-1}]]` of power series in `n - 1` variables over the Witt vectors
of `k`, the underlying ring of Lubin–Tate's `E(k, Γ)` for `Γ` of height `n`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.10, unnumbered (Construction of the
universal deformation).
Catalogue: ht-con-universal-deformation-of-a-formal-group-law-lubin-tate. -/
abbrev LubinTateRing (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] (n : ℕ) : Type u :=
  MvPowerSeries (Fin (n - 1)) (WittVector p k)

/-- The Lubin–Tate universal deformations of `(k, Γ) ∈ FG` of height `n`: the universal
deformations `(F, i)` of `(k, Γ)` to `W(k)[[u₁, …, u_{n-1}]]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §5.10, unnumbered (Construction of the
universal deformation).
Catalogue: ht-con-universal-deformation-of-a-formal-group-law-lubin-tate. -/
def LubinTateDeformation (X : FG.{u} p n)
    [IsAdicComplete (maximalIdeal (LubinTateRing p X.k n)) (LubinTateRing p X.k n)] : Type u :=
  {D : Def X.Γ (LubinTateRing p X.k n) // D.IsUniversal}

/-- `(G', i ∘ j)` is a pushforward of the deformation `(G, i)` of `(k₁, Γ₁)` along
`α = (j, f) : (k₁, Γ₁) → (k₂, Γ₂)`: there is an isomorphism `g : G → G'` over `B` lifting
`i_* f`, i.e. `π_* g = i_* f` as power series over `B/m`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.6, unnumbered.
Catalogue: ht-con-functor-k-e-k-from-fg-op-to-complete-local-rings. -/
def Def.IsPushforward {X Y : FG.{u} p n} (α : X ⟶ Y) {B : Type v} [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] (D : Def X.Γ B) (D' : Def Y.Γ B) : Prop :=
  D'.i = D.i.comp (FG.Hom.ringHom α) ∧ ∃ g : D.G ⟶ D'.G,
    PowerSeries.map (residue B) (FormalGroup.Iso.hom g) =
      PowerSeries.map D.i (FormalGroup.Iso.hom (FG.Hom.iso α))

/-- The functor `FG^op → {complete local rings}`, `(k, Γ) ↦ E(k, Γ)`, for a choice `U` of
universal deformations: `α : (k₁, Γ₁) → (k₂, Γ₂)` goes to the local map `E(k₂, Γ₂) → E(k₁, Γ₁)`
classifying a pushforward of the universal deformation of `(k₁, Γ₁)` along `α`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.6, unnumbered.
Catalogue: ht-con-functor-k-e-k-from-fg-op-to-complete-local-rings. -/
structure LubinTateFunctor (U : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ) where
  /-- The map `E(k₂, Γ₂) → E(k₁, Γ₁)` induced by `α`. -/
  map {X Y : FG.{u} p n} (α : X ⟶ Y) : (U Y).E →+* (U X).E
  /-- The induced map is local. -/
  isLocalHom_map {X Y : FG.{u} p n} (α : X ⟶ Y) : IsLocalHom (map α)
  /-- It classifies a pushforward of the universal deformation of `(k₁, Γ₁)` along `α`. -/
  isPushforward_map {X Y : FG.{u} p n} (α : X ⟶ Y) :
    haveI := isLocalHom_map α
    Def.IsPushforward α (U X).toDef ((U Y).toDef.baseChange (map α))
  /-- Functoriality: identities. -/
  map_id (X : FG.{u} p n) : map (𝟙 X) = RingHom.id (U X).E
  /-- Functoriality: composites (contravariantly). -/
  map_comp {X Y Z : FG.{u} p n} (α : X ⟶ Y) (β : Y ⟶ Z) : map (α ≫ β) = (map α).comp (map β)

/-- The functor `FG^op ⥤ CommRingCat`, `(k, Γ) ↦ E(k, Γ)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.6, unnumbered.
Catalogue: ht-con-functor-k-e-k-from-fg-op-to-complete-local-rings. -/
def LubinTateFunctor.toFunctor {U : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
    (L : LubinTateFunctor U) : (FG.{u} p n)ᵒᵖ ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (U X.unop).E
  map α := CommRingCat.ofHom (L.map α.unop)
  map_id X := by rw [unop_id, L.map_id]; rfl
  map_comp α β := by rw [unop_comp, L.map_comp, CommRingCat.ofHom_comp]

/-- The morphism `(id, γ) : (k, Γ) → (k, Γ)` of `FG` given by an automorphism `γ ∈ Aut(Γ)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.4, unnumbered.
Catalogue: ht-con-action-of-aut-on-the-universal-deformation-ring. -/
def FG.autHom (X : FG.{u} p n) (γ : Aut X.Γ) : X ⟶ X :=
  FG.Hom.mk (RingHom.id X.k) γ.hom

/-- The action of `γ ∈ Aut(Γ)` on `E(k, Γ)`: the map classifying the deformation obtained from
the universal one by lifting `i_* γ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §4.4, unnumbered.
Catalogue: ht-con-action-of-aut-on-the-universal-deformation-ring. -/
abbrev LubinTateFunctor.autAction {U : ∀ X : FG.{u} p n, UniversalDeformation.{u, u} X.Γ}
    (L : LubinTateFunctor U) (X : FG.{u} p n) (γ : Aut X.Γ) : (U X).E →+* (U X).E :=
  L.map (X.autHom γ)

end FormalGroup
