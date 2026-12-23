import Canon.RepresentationTheory.Endoscopy.KGroup
import Canon.AlgebraicGeometry.Group.Linear.Reductive.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.Parabolic.Sanity
import Canon.AlgebraicGeometry.Group.Reductive.SimplyConnectedCover.Sanity
import Canon.NumberTheory.Automorphic.LGroup.Geometric.Sanity
import Canon.NumberTheory.LocalField.Classification.Sanity
import Canon.NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic
import Canon.AlgebraicGeometry.Shimura.KottwitzTriple
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGroup.KGroup.Sanity

open AffineGroupScheme

section General

variable {F : Type u} [Field F] [PerfectField F] {Ω : Type u} [Field Ω] [Algebra F Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {ι : Type*}

local notation "K̄" => CommAlgCat.of F (AlgebraicClosure F)

omit [PerfectField F] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- A smooth connected group with finitely many `K̄`-points is trivial (the argument of
`SimplyConnectedCoverExample.isSimplyConnected_trivialGroup`). -/
theorem subsingleton_obj_of_finite (G' : CommAlgCat.{u} F ⥤ GrpCat.{u})
    [(G' ⋙ forget GrpCat).IsCorepresentable] (hs : IsSmooth G') (hc : IsConnected G')
    (hfin : Finite (G'.obj K̄)) (R : CommAlgCat.{u} F) : Subsingleton (G'.obj R) := by
  let A := AlgebraicGeometry.FunctorOfPoints.ringOfFunctions
    (C := CommAlgCat.{u} F) (G' ⋙ forget GrpCat)
  let E := (G' ⋙ forget GrpCat).corepresentableBy
  have : Algebra.FiniteType F A := hs.1
  have : _root_.IsReduced A := Example.isReduced_of_isSmooth F G' hs
  have : PreconnectedSpace (PrimeSpectrum A) := hc.toPreconnectedSpace
  have : Finite ((G' ⋙ forget GrpCat).obj K̄) := hfin
  have : Finite (A →ₐ[F] AlgebraicClosure F) :=
    Finite.of_injective (fun f => E.homEquiv (CommAlgCat.ofHom f)) fun f g h => by
      exact congrArg CommAlgCat.Hom.hom (E.homEquiv.injective h)
  let e : A →ₐ[F] F := (E.homEquiv.symm (1 : G'.obj (CommAlgCat.of F F))).hom
  have key : ∀ R (f g : A ⟶ R), f = g := fun R f g => CommAlgCat.hom_ext <| AlgHom.ext fun a => by
    rw [SimplyConnectedCoverExample.eq_algebraMap_of_finite_algHom F e a, f.hom.commutes,
      g.hom.commutes]
  exact ⟨fun x y => E.homEquiv.symm.injective (key _ _ _)⟩

/-- A group with commuting elements has trivial commutator subgroup. -/
theorem commutator_eq_bot_of_mul_comm (M : Type*) [Group M] (h : ∀ a b : M, a * b = b * a) :
    commutator M = ⊥ := by
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact fun x _ => Subgroup.mem_centralizer_iff.mpr fun y _ => h y x

omit [PerfectField F] in
/-- Being quasisplit is invariant under isomorphism of groups over `F`.
Catalogue: nt-def-quasisplit-inner-form. -/
theorem isQuasiSplit_of_iso {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} (e : G ≅ H)
    (h : AlgebraicGroup.IsQuasiSplit G) : AlgebraicGroup.IsQuasiSplit H :=
  let ⟨D, ⟨f⟩⟩ := h
  ⟨D, ⟨e.symm ≪≫ f⟩⟩

/-- The trivial cocharacter `t ↦ 1` of a group `H` (`P_H(1) = Z_H(1) = H`). -/
def oneCochar (H : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    AlgebraicTorus.weilRestrictionGm (F := F) F ⋙ forget₂ CommGrpCat GrpCat ⟶ H where
  app _ := GrpCat.ofHom 1
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (H.map f).hom).symm)

/-- The group identity behind `conjTwist_galois`, for abstract homomorphisms standing for
`ψ_αβ`, `ψ_βα`, the Galois actions, the covers and `ψ_αβ,sc`. -/
theorem conj_galois_aux {Gα Gβ Sα Sβ : Type*} [Group Gα] [Group Gβ] [Group Sα] [Group Sβ]
    (A : Gβ →* Gα) (B : Gα →* Gβ) (tα tα' : Gα →* Gα) (tβ : Gβ →* Gβ) (sα : Sα →* Gα)
    (sβ : Sβ →* Gβ) (Asc : Sβ →* Sα) (σα : Sα →* Sα) (σβ : Sβ →* Sβ) (u gα : Sα) (gβ : Sβ)
    (y : Gα) (hgal : ∀ z, A (tβ (B (tα' z))) = sα u * z * (sα u)⁻¹)
    (hτ : ∀ z, tα' (tα z) = z) (hτ' : ∀ z, tα (tα' z) = z)
    (hsc : ∀ x, sα (Asc x) = A (sβ x)) (hnα : ∀ x, sα (σα x) = tα (sα x))
    (hnβ : ∀ x, sβ (σβ x) = tβ (sβ x)) :
    (MulAut.conj (sα gα)).toMonoidHom.comp (A.comp (MulAut.conj (sβ gβ)⁻¹).toMonoidHom)
      (tβ ((MulAut.conj (sβ gβ)).toMonoidHom.comp (B.comp (MulAut.conj (sα gα)⁻¹).toMonoidHom)
        (tα' y))) =
    sα (gα * Asc (gβ⁻¹ * σβ gβ) * u * (σα gα)⁻¹) * y *
      (sα (gα * Asc (gβ⁻¹ * σβ gβ) * u * (σα gα)⁻¹))⁻¹ := by
  have hgal2 : ∀ w, A (tβ (B w)) = sα u * tα w * (sα u)⁻¹ := fun w => by
    rw [← hgal, hτ]
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_coe,
    Function.comp_apply, MulAut.conj_apply, MulAut.conj_inv_apply, map_mul, map_inv, hgal2,
    hτ', hsc, hnα, hnβ]
  group

omit [PerfectField F] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- `pointMap` along the identity `Ω → Ω` is the identity of `G(Ω)`. -/
theorem pointMap_self (H : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (x : H.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))) :
    pointMap H (.of Ω Ω) x = x := by
  have h : (CommAlgCat.restrictScalarsAlgebraMap F Ω).map
      (CommAlgCat.ofHom (Algebra.ofId Ω Ω)) = 𝟙 _ := by
    ext; rfl
  change (H.map _).hom x = x
  rw [h, H.map_id, GrpCat.id_apply]

variable [TopologicalSpace F] [IsLocalField F]

variable [Fact (IsLocalField.IsNonarchimedean F)]

end General

end AlgebraicGroup.KGroup.Sanity

namespace AlgebraicGroup.KGroup.Sanity

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineGroupScheme HopfAlgebra WithConv
open scoped TensorProduct

open AlgebraicGroup

section InnerTwist

variable {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- `τ⁻¹` followed by `τ` is the identity of `Ω` as an `F`-algebra. -/
theorem galoisEnd_symm_comp (τ : Ω ≃ₐ[F] Ω) :
    galoisEnd Ω τ.symm ≫ galoisEnd Ω τ = 𝟙 _ := by
  ext x
  exact τ.apply_symm_apply x

/-- The base change to `Ω` of an isomorphism defined over `F` is an inner twist (`g = 1`). -/
theorem isInnerTwist_baseChange {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} (e : H ≅ G) :
    IsInnerTwist (Functor.isoWhiskerLeft (CommAlgCat.restrictScalarsAlgebraMap F Ω) e) := by
  intro τ
  refine ⟨1, fun y => ?_⟩
  rw [one_mul, inv_one, mul_one]
  have key : G.map (galoisEnd Ω τ.symm) ≫ e.inv.app _ ≫ H.map (galoisEnd Ω τ) ≫ e.hom.app _ =
      𝟙 _ := by
    rw [← e.inv.naturality_assoc, e.inv_hom_id_app, Category.comp_id, ← G.map_comp,
      galoisEnd_symm_comp, G.map_id]
  exact congrArg (fun f => f.hom y) key

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- Agreement with Canon: `galoisEnd` is `galoisHom` of
`Canon.AlgebraicGeometry.Shimura.KottwitzTriple` (`τ ∈ Aut(Ω/F)` as an endomorphism of `Ω`).
Catalogue: nt-def-local-k-group. -/
theorem galoisEnd_eq_galoisHom (τ : Ω ≃ₐ[F] Ω) :
    galoisEnd Ω τ = AlgebraicGroup.galoisHom F Ω τ :=
  rfl

/-- Agreement with Canon: `ψ : H_Ω ≅ G_Ω` is an inner twist (`ψ ∘ τ(ψ)⁻¹ = Int(g)`, `g ∈ G(Ω)`)
iff it underlies an `AlgebraicGroup.InnerTwist` of `KottwitzTriple` (`ψ⁻¹ ∘ τψ = Int(h)`,
`h ∈ H(Ω)`): the two cocycles are inverse up to conjugation by `ψ`, `h = ψ⁻¹(g⁻¹)`.
Catalogue: nt-def-local-k-group. -/
theorem isInnerTwist_iff_exists_innerTwist {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (ψ : AffineGroupScheme.restrictBase Ω H ≅ AffineGroupScheme.restrictBase Ω G) :
    IsInnerTwist ψ ↔ ∃ a : AlgebraicGroup.InnerTwist F Ω H G, a.iso = ψ := by
  let X := (CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω)
  let A : H.obj X →* G.obj X := (ψ.hom.app (.of Ω Ω)).hom
  let B : G.obj X →* H.obj X := (ψ.inv.app (.of Ω Ω)).hom
  have hBA : ∀ x, B (A x) = x := fun x =>
    congrArg (fun f => f.hom x) (ψ.hom_inv_id_app (CommAlgCat.of Ω Ω))
  have hAB : ∀ y, A (B y) = y := fun y =>
    congrArg (fun f => f.hom y) (ψ.inv_hom_id_app (CommAlgCat.of Ω Ω))
  have hG : ∀ (τ : Ω ≃ₐ[F] Ω) (y : G.obj X),
      (G.map (galoisEnd Ω τ)).hom ((G.map (galoisEnd Ω τ.symm)).hom y) = y := fun τ y => by
    rw [← GrpCat.comp_apply, ← G.map_comp, galoisEnd_symm_comp, G.map_id, GrpCat.id_apply]
  have hG' : ∀ (τ : Ω ≃ₐ[F] Ω) (y : G.obj X),
      (G.map (galoisEnd Ω τ.symm)).hom ((G.map (galoisEnd Ω τ)).hom y) = y := fun τ y => by
    simpa using hG τ.symm y
  have hH : ∀ (τ : Ω ≃ₐ[F] Ω) (x : H.obj X),
      (H.map (galoisEnd Ω τ)).hom ((H.map (galoisEnd Ω τ.symm)).hom x) = x := fun τ x => by
    rw [← GrpCat.comp_apply, ← H.map_comp, galoisEnd_symm_comp, H.map_id, GrpCat.id_apply]
  have hH' : ∀ (τ : Ω ≃ₐ[F] Ω) (x : H.obj X),
      (H.map (galoisEnd Ω τ.symm)).hom ((H.map (galoisEnd Ω τ)).hom x) = x := fun τ x => by
    simpa using hH τ.symm x
  constructor
  · intro h
    refine ⟨⟨ψ, fun τ => ?_⟩, rfl⟩
    obtain ⟨g, hg⟩ := h τ
    refine ⟨B g⁻¹, fun (x : H.obj X) => ?_⟩
    change B ((G.map (galoisEnd Ω τ)).hom (A ((H.map (galoisEnd Ω τ.symm)).hom x))) =
      B g⁻¹ * x * (B g⁻¹)⁻¹
    have key := hg ((G.map (galoisEnd Ω τ)).hom (A ((H.map (galoisEnd Ω τ.symm)).hom x)))
    change A ((H.map (galoisEnd Ω τ)).hom (B ((G.map (galoisEnd Ω τ.symm)).hom
      ((G.map (galoisEnd Ω τ)).hom (A ((H.map (galoisEnd Ω τ.symm)).hom x)))))) = _ at key
    rw [hG', hBA, hH] at key
    have : (G.map (galoisEnd Ω τ)).hom (A ((H.map (galoisEnd Ω τ.symm)).hom x)) =
        g⁻¹ * A x * g := by
      rw [key]; group
    rw [this, map_mul, map_mul, hBA, map_inv, inv_inv]
  · rintro ⟨a, rfl⟩ τ
    obtain ⟨h, hh⟩ : ∃ h : H.obj X, ∀ x : H.obj X,
        B ((G.map (galoisEnd Ω τ)).hom (A ((H.map (galoisEnd Ω τ.symm)).hom x))) =
          h * x * h⁻¹ := a.isInner τ
    refine ⟨A h⁻¹, fun (y : G.obj X) => ?_⟩
    have key := hh ((H.map (galoisEnd Ω τ)).hom (B ((G.map (galoisEnd Ω τ.symm)).hom y)))
    rw [hH', hAB, hG] at key
    change A ((H.map (galoisEnd Ω τ)).hom (B ((G.map (galoisEnd Ω τ.symm)).hom y))) =
      A h⁻¹ * y * (A h⁻¹)⁻¹
    have : (H.map (galoisEnd Ω τ)).hom (B ((G.map (galoisEnd Ω τ.symm)).hom y)) =
        h⁻¹ * B y * h := by
      rw [key]; group
    rw [this, map_mul, map_mul, hAB, map_inv, inv_inv]

end InnerTwist

section DescentAgreement

/-- A `Γ`-equivariant group homomorphism `φ : A →* B` carries continuous crossed
homomorphisms `Γ → A` to continuous crossed homomorphisms `Γ → B` (`a ↦ φ ∘ a`). -/
def crossedHomMap {Γ A B : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [Group B]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] (φ : A →* B)
    (hφ : ∀ (σ : Γ) a, φ (σ • a) = σ • φ a) (a : ContinuousCrossedHom Γ A) :
    ContinuousCrossedHom Γ B where
  toFun σ := φ (a.toFun σ)
  map_mul' σ τ := by rw [a.map_mul', map_mul, hφ]
  isLocallyConstant' := a.isLocallyConstant'.comp _

/-- `φ ∘ 1 = 1`. -/
theorem crossedHomMap_one {Γ A B : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [Group B]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] (φ : A →* B)
    (hφ : ∀ (σ : Γ) a, φ (σ • a) = σ • φ a) : crossedHomMap φ hφ 1 = 1 := by
  change (⟨fun σ => φ 1, _, _⟩ : ContinuousCrossedHom Γ B) = ⟨fun _ => 1, _, _⟩
  simp only [map_one]

/-- The map `H¹(Γ, A) → H¹(Γ, B)` induced by a `Γ`-equivariant `φ : A →* B`. -/
def h1MapOfEquivariant {Γ A B : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [Group B]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] (φ : A →* B)
    (hφ : ∀ (σ : Γ) a, φ (σ • a) = σ • φ a) : NonAbelianH1 Γ A → NonAbelianH1 Γ B :=
  Quotient.map (crossedHomMap φ hφ) fun _ b ⟨g, h⟩ => ⟨φ g, fun σ => by
    change φ (b.toFun σ) = _
    rw [h σ, map_mul, map_mul, map_inv, hφ]; rfl⟩

/-- The bijection `H¹(Γ, A) ≃ H¹(Γ, B)` induced by a `Γ`-equivariant `φ : A ≃* B`. -/
def h1Equiv {Γ A B : Type*} [Group Γ] [TopologicalSpace Γ] [Group A] [Group B]
    [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] (φ : A ≃* B)
    (hφ : ∀ (σ : Γ) a, φ (σ • a) = σ • φ a) : NonAbelianH1 Γ A ≃ NonAbelianH1 Γ B where
  toFun := h1MapOfEquivariant φ.toMonoidHom hφ
  invFun := h1MapOfEquivariant φ.symm.toMonoidHom fun σ b => by
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_eq, hφ, MulEquiv.apply_symm_apply]
  left_inv := by
    rintro ⟨a⟩
    exact congrArg (Quotient.mk _) (by
      cases a; simp only [crossedHomMap, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply])
  right_inv := by
    rintro ⟨a⟩
    exact congrArg (Quotient.mk _) (by
      cases a; simp only [crossedHomMap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply])

variable (F : Type u) [Field F]

/-- The identity of `kˢ = SeparableClosure F` from this module's `F`-algebra `kˢ`
(restricted from `kˢ` along `F → kˢ`, on which `G(Ω)` is taken) to Descent's `F`-algebra `kˢ`
(on which `G(kˢ)` is taken); the two objects are not definitionally equal. -/
def separableClosureIso :
    (CommAlgCat.restrictScalarsAlgebraMap F (SeparableClosure F)).obj
        (.of (SeparableClosure F) (SeparableClosure F)) ≅ CommAlgCat.of F (SeparableClosure F) :=
  letI X := (CommAlgCat.restrictScalarsAlgebraMap F (SeparableClosure F)).obj
    (.of (SeparableClosure F) (SeparableClosure F))
  { hom := ConcreteCategory.ofHom (C := CommAlgCat.{u} F) (X := X)
      (Y := CommAlgCat.of F (SeparableClosure F))
      { RingHom.id (SeparableClosure F) with commutes' := fun _ => rfl }
    inv := ConcreteCategory.ofHom (C := CommAlgCat.{u} F)
      (X := CommAlgCat.of F (SeparableClosure F)) (Y := X)
      { RingHom.id (SeparableClosure F) with commutes' := fun _ => rfl }
    hom_inv_id := by ext; rfl
    inv_hom_id := by ext; rfl }

variable {F}

/-- `G(separableClosureIso)` intertwines `galoisMulDistribMulAction` of this module with
Descent's `CategoryTheory.Functor.galoisMulDistribMulAction`. -/
theorem separableClosureIso_intertwines (G : CommAlgCat.{u} F ⥤ GrpCat.{u})
    (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) x :
    (G.map (separableClosureIso F).hom).hom (τ • x) =
      τ • (G.map (separableClosureIso F).hom).hom x := by
  change (G.map (galoisEnd _ τ) ≫ G.map (separableClosureIso F).hom).hom x =
    (G.map (separableClosureIso F).hom ≫ G.map (CommAlgCat.ofHom τ.toAlgHom)).hom x
  rw [← G.map_comp, ← G.map_comp, show galoisEnd _ τ ≫ (separableClosureIso F).hom =
    (separableClosureIso F).hom ≫ CommAlgCat.ofHom τ.toAlgHom by ext; rfl]

/-- Agreement with Canon: at `Ω = kˢ = SeparableClosure F`, the action `τ • g = G(τ)(g)` of
`Aut(Ω/F)` on `G(Ω)` (`galoisMulDistribMulAction`) is Descent's action
`CategoryTheory.Functor.galoisMulDistribMulAction` on `G(kˢ)`, under `G` of an identification `e`
of the two `F`-algebras underlying `kˢ`.
Catalogue: nt-def-local-k-group. -/
theorem galoisAction_agrees (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    ∃ e : (CommAlgCat.restrictScalarsAlgebraMap F (SeparableClosure F)).obj
        (.of (SeparableClosure F) (SeparableClosure F)) ≅ CommAlgCat.of F (SeparableClosure F),
      ∀ (τ : SeparableClosure F ≃ₐ[F] SeparableClosure F) x,
        (G.map e.hom).hom (τ • x) = τ • (G.map e.hom).hom x :=
  ⟨separableClosureIso F, separableClosureIso_intertwines G⟩

/-- Agreement with Canon: at `Ω = kˢ`, the sets `H¹(Γ_F, G(Ω))` over which `KGroup.injective_class`
and `KGroup.range_class` quantify are Descent's `H¹(k, G)` (`CategoryTheory.Functor.galoisH1`):
`a ↦ G(e) ∘ a` induces a bijection sending the base point to the base point.
Catalogue: nt-def-local-k-group. -/
theorem exists_h1Equiv_galoisH1 (G : CommAlgCat.{u} F ⥤ GrpCat.{u}) :
    ∃ E : NonAbelianH1 (SeparableClosure F ≃ₐ[F] SeparableClosure F)
        (G.obj ((CommAlgCat.restrictScalarsAlgebraMap F (SeparableClosure F)).obj
          (.of (SeparableClosure F) (SeparableClosure F)))) ≃ G.galoisH1 F,
      E 1 = 1 ∧ ∀ a, ∃ b, E (Quotient.mk _ a) = Quotient.mk _ b ∧
        ∀ τ, b.toFun τ = (G.map (separableClosureIso F).hom).hom (a.toFun τ) := by
  let φ := (G.mapIso (separableClosureIso F)).groupIsoToMulEquiv
  refine ⟨h1Equiv φ (separableClosureIso_intertwines G), ?_, fun a => ⟨_, rfl, fun _ => rfl⟩⟩
  exact congrArg (Quotient.mk _) (crossedHomMap_one _ _)

end DescentAgreement

section NonInstance

variable (F : Type u) [Field F]

/-- The constant group functor `R ↦ ℤ/2` (not a group scheme: its value at the zero
algebra is not trivial). -/
def constZModTwo : CommAlgCat.{u} F ⥤ GrpCat.{u} :=
  (Functor.const _).obj (GrpCat.of (ULift.{u} (Multiplicative (ZMod 2))))

/-- Every quasi-split form has one point over the zero `F`-algebra, since its points lie in
`Hom(H, E ⊗ 0)` and `E ⊗ 0 = 0`. -/
theorem subsingleton_quasiSplitForm_punit (D : QuasiSplitDatum F) :
    Subsingleton ((quasiSplitForm D.E D.pinning D.ρ (MonoidHom.id _)).obj
      (CommAlgCat.of F PUnit.{u + 1})) := by
  have : Subsingleton (D.E ⊗[F] PUnit.{u + 1}) := subsingleton_of_zero_eq_one <| by
    rw [Algebra.TensorProduct.one_def, show (1 : PUnit.{u + 1}) = 0 from rfl,
      TensorProduct.tmul_zero]
  have hs : Subsingleton ((MonoidalCategory.tensorLeft (CommAlgCat.of F D.E)).obj
      (CommAlgCat.of F PUnit.{u + 1})) := this
  refine ⟨fun x y => Subtype.ext (Units.ext ?_)⟩
  exact congrArg WithConv.toConv (AlgHom.ext fun _ => Subsingleton.elim _ _)

/-- Non-instance: the constant group functor `R ↦ ℤ/2` is not quasisplit (every quasi-split form
is trivial at the zero `F`-algebra, `ℤ/2` is not).
Catalogue: nt-def-quasisplit-inner-form. -/
theorem not_isQuasiSplit_constZModTwo : ¬ AlgebraicGroup.IsQuasiSplit (constZModTwo F) := by
  rintro ⟨D, ⟨e⟩⟩
  have := subsingleton_quasiSplitForm_punit F D
  let f := (e.hom.app (CommAlgCat.of F PUnit.{u + 1})).hom
  have h := (ConcreteCategory.bijective_of_isIso (e.hom.app (CommAlgCat.of F PUnit.{u + 1}))).1
    (Subsingleton.elim (f (⟨Multiplicative.ofAdd 0⟩ : ULift.{u} (Multiplicative (ZMod 2))))
      (f ⟨Multiplicative.ofAdd 1⟩))
  exact absurd (congrArg (fun x : ULift.{u} (Multiplicative (ZMod 2)) => x.down.toAdd) h)
    (by decide)

end NonInstance

section Torus

variable (k : Type) [Field k]

/-- Characters: `𝔾_m(S) = Hom(ℤ, S)` under the convolution product. -/
def charEquiv (S : Type) [CommRing S] [Algebra k S] :
    WithConv (AddMonoidAlgebra k ℤ →ₐ[k] S) ≃* (Multiplicative ℤ →* S) where
  toFun φ := (AddMonoidAlgebra.lift k S ℤ).symm φ.ofConv
  invFun χ := toConv (AddMonoidAlgebra.lift k S ℤ χ)
  left_inv φ := by simp
  right_inv χ := by simp
  map_mul' φ ψ := by
    ext
    simp [AlgHom.convMul_apply]

/-- `G(S) → Sˣ`, `g ↦ g(t)` for the generator `t = [1]` of `k[ℤ]`. -/
def evalPt (S : Type) [CommRing S] [Algebra k S] : Points k (AddMonoidAlgebra k ℤ) S →* Sˣ :=
  Units.map ((⟨⟨fun χ => χ (Multiplicative.ofAdd 1), rfl⟩, fun _ _ => rfl⟩ :
    (Multiplicative ℤ →* S) →* S).comp (charEquiv k S).toMonoidHom)

theorem evalPt_bijective (S : Type) [CommRing S] [Algebra k S] :
    Function.Bijective (evalPt k S) := by
  refine ⟨fun g h hgh => Units.ext ((charEquiv k S).injective
    (MonoidHom.ext_mint (congrArg Units.val hgh))), fun u => ?_⟩
  let a := (charEquiv k S).symm ((Units.coeHom S).comp (zpowersHom Sˣ u))
  let b := (charEquiv k S).symm ((Units.coeHom S).comp (zpowersHom Sˣ u⁻¹))
  have hab : a * b = 1 := (charEquiv k S).injective (by
    rw [map_mul, map_one, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact MonoidHom.ext_mint (by simp))
  have hba : b * a = 1 := (charEquiv k S).injective (by
    rw [map_mul, map_one, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact MonoidHom.ext_mint (by simp))
  refine ⟨⟨a, b, hab, hba⟩, Units.ext ?_⟩
  change (charEquiv k S a) (Multiplicative.ofAdd 1) = u
  rw [MulEquiv.apply_symm_apply]
  simp

/-- `Sˣ ≅ G(S)` for `G = 𝔾_m = Spec k[ℤ]`. -/
def ptEquiv (S : Type) [CommRing S] [Algebra k S] : Sˣ ≃* Points k (AddMonoidAlgebra k ℤ) S :=
  (MulEquiv.ofBijective (evalPt k S) (evalPt_bijective k S)).symm

theorem evalPt_ptEquiv (S : Type) [CommRing S] [Algebra k S] (u : Sˣ) :
    evalPt k S (ptEquiv k S u) = u :=
  (MulEquiv.ofBijective (evalPt k S) (evalPt_bijective k S)).apply_symm_apply u

theorem evalPt_pointsMap {S S' : Type} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    (f : S →ₐ[k] S') (g : Points k (AddMonoidAlgebra k ℤ) S) :
    evalPt k S' (pointsMap k _ f g) = Units.map (f : S →* S') (evalPt k S g) :=
  Units.ext rfl

/-- The pinning of the split torus `𝔾_m` (no simple roots). -/
def gmPinning : (LGroupGeometricSanity.splitTorus k).Pinning :=
  ⟨LGroupGeometricSanity.emptyBase ℤ, fun i => i.1.elim, fun i => i.1.elim⟩

/-- The trivial Galois datum `ρ = 1 : Gal(k/k) → Aut(𝔾_m, T, B, ∅)`. -/
abbrev rhoOne : (k ≃ₐ[k] k) →* (gmPinning k).pinnedAut := 1

/-- For `E = k`, `ρ = 1` the descent condition is empty: `G^ρ(R) = G(k ⊗ R)`. -/
theorem galoisTwistFormPoints_eq_top (R : CommAlgCat.{0} k) :
    quasiSplitFormPoints k (gmPinning k) (rhoOne k) (MonoidHom.id _) R = ⊤ := by
  refine eq_top_iff.mpr fun g _ => Subgroup.mem_iInf.mpr fun σ => ?_
  have hσ : CommAlgCat.ofHom σ.toAlgHom = 𝟙 (CommAlgCat.of k k) := by
    ext
  change ((galoisTwist k _ _ σ).app R).hom g = g
  simp only [galoisTwist, hσ, MonoidalCategory.id_whiskerRight]
  rfl

/-- `Rˣ ≅ G^ρ(R) = G(k ⊗ R)` for `G = 𝔾_m`, `E = k`, `ρ = 1`. -/
def gmIsoApp (R : CommAlgCat.{0} k) : (AffineGroupScheme.multiplicativeGroup k).obj R ≃*
    (quasiSplitForm k (gmPinning k) (rhoOne k) (MonoidHom.id _)).obj R :=
  ((Units.mapEquiv (Algebra.TensorProduct.lid k R).symm.toMulEquiv).trans
    (ptEquiv k (k ⊗[k] R))).trans
    (Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr (galoisTwistFormPoints_eq_top k R).symm))

/-- `𝔾_m` is the quasi-split form of the pinned split torus `𝔾_m` for `E = k`, `ρ = 1`. -/
def gmIso : AffineGroupScheme.multiplicativeGroup k ≅
    quasiSplitForm k (gmPinning k) (rhoOne k) (MonoidHom.id _) :=
  NatIso.ofComponents (fun R => (gmIsoApp k R).toGrpIso) fun {R S} f => by
    ext u
    apply Subtype.ext
    apply (evalPt_bijective k _).1
    change evalPt k _ (ptEquiv k _ _) = evalPt k _ (pointsMap k _ _ (ptEquiv k _ _))
    rw [evalPt_pointsMap, evalPt_ptEquiv, evalPt_ptEquiv]
    ext
    change (Algebra.TensorProduct.lid k S).symm (f.hom ((show Rˣ from u) : R)) =
      Algebra.TensorProduct.map (AlgHom.id k k) f.hom
        ((Algebra.TensorProduct.lid k R).symm ((show Rˣ from u) : R))
    simp [Algebra.TensorProduct.lid_symm_apply]

end Torus

section U1

variable (k : Type) [Field k]

/-- Inversion `g ↦ g⁻¹` on `𝔾_m(S)`, transported from `Sˣ` through `evalPt`. -/
def invApp (S : Type) [CommRing S] [Algebra k S] :
    Points k (AddMonoidAlgebra k ℤ) S ≃* Points k (AddMonoidAlgebra k ℤ) S :=
  (MulEquiv.ofBijective (evalPt k S) (evalPt_bijective k S)).trans
    ((MulEquiv.inv Sˣ).trans (MulEquiv.ofBijective (evalPt k S) (evalPt_bijective k S)).symm)

theorem evalPt_invApp (S : Type) [CommRing S] [Algebra k S] (g) :
    evalPt k S (invApp k S g) = (evalPt k S g)⁻¹ :=
  (MulEquiv.ofBijective (evalPt k S) (evalPt_bijective k S)).apply_symm_apply _

theorem invApp_pointsMap {S S' : Type} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    (f : S →ₐ[k] S') (g : Points k (AddMonoidAlgebra k ℤ) S) :
    invApp k S' (pointsMap k _ f g) = pointsMap k _ f (invApp k S g) := by
  apply (evalPt_bijective k _).1
  rw [evalPt_invApp, evalPt_pointsMap, evalPt_pointsMap, evalPt_invApp, map_inv]

theorem invApp_invApp (S : Type) [CommRing S] [Algebra k S]
    (g : Points k (AddMonoidAlgebra k ℤ) S) : invApp k S (invApp k S g) = g := by
  apply (evalPt_bijective k _).1
  rw [evalPt_invApp, evalPt_invApp, inv_inv]

/-- Inversion of the split torus `𝔾_m = Spec k[ℤ]`, an automorphism of the group functor. -/
def gmInv : Aut (convPointsFunctor k (AddMonoidAlgebra k ℤ)) :=
  NatIso.ofComponents (fun R => (invApp k R).toGrpIso) fun f => by
    ext g
    exact invApp_pointsMap k f.hom g

theorem val_evalPt_torusPoint (R : Type) [CommRing R] [Algebra k R]
    (t : Multiplicative ℤ →* R) :
    (evalPt k R (torusPoint ((LGroupGeometricSanity.splitTorus k).torus :
      AddMonoidAlgebra k ℤ →ₐ[k] AddMonoidAlgebra k ℤ) t) : R) = t (Multiplicative.ofAdd 1) := by
  change (AddMonoidAlgebra.lift k R ℤ t) (AddMonoidAlgebra.single 1 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]

/-- Inversion is a pinned automorphism of the pinned split torus `𝔾_m`, acting on `X = ℤ` by `-1`.
-/
theorem isPinnedAut_gmInv : (gmPinning k).IsPinnedAut (gmInv k) (AddEquiv.neg ℤ) := by
  refine ⟨fun R t => ?_, Equiv.refl _, fun i => i.1.elim⟩
  apply (evalPt_bijective k _).1
  change evalPt k R (invApp k R _) = _
  rw [evalPt_invApp]
  refine inv_eq_of_mul_eq_one_left (Units.ext ?_)
  rw [Units.val_mul, val_evalPt_torusPoint, val_evalPt_torusPoint, Units.val_one]
  change t (Multiplicative.ofAdd (-1)) * t (Multiplicative.ofAdd 1) = 1
  rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]

/-- Inversion as an element of `Aut(𝔾_m, T, B, ∅)`. -/
def gmInvPinned : (gmPinning k).pinnedAut := ⟨gmInv k, AddEquiv.neg ℤ, isPinnedAut_gmInv k⟩

/-- On a group of order two, `σ ↦ a` for `σ ≠ 1` is a homomorphism when `a² = 1`. -/
def orderTwoHom {Γ M : Type*} [Group Γ] [Group M] (hΓ : Nat.card Γ = 2) (a : M)
    (ha : a * a = 1) : Γ →* M := by
  classical
  exact
  { toFun := fun σ => if σ = 1 then 1 else a
    map_one' := if_pos rfl
    map_mul' := fun σ τ => by
      by_cases hσ : σ = 1
      · subst hσ; simp only [one_mul, if_true]
      by_cases hτ : τ = 1
      · subst hτ; simp only [mul_one, if_true]
      obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : Γ)).mp hΓ
      have hστ : σ * τ = 1 := by
        rw [hy τ hτ, ← hy σ hσ, ← pow_two, ← hΓ, pow_card_eq_one']
      simp only [hστ, hσ, hτ, if_true, if_false, ha] }

theorem orderTwoHom_apply {Γ M : Type*} [Group Γ] [Group M] (hΓ : Nat.card Γ = 2) (a : M)
    (ha : a * a = 1) {σ : Γ} (hσ : σ ≠ 1) : orderTwoHom hΓ a ha σ = a := by
  classical
  exact if_neg hσ

theorem card_gal_galoisField_three_two :
    Nat.card (GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, GaloisField.finrank 3 two_ne_zero]

theorem gmInvPinned_mul_self : gmInvPinned k * gmInvPinned k = 1 :=
  Subtype.ext (Iso.ext (NatTrans.ext (funext fun R =>
    GrpCat.hom_ext (MonoidHom.ext fun g => invApp_invApp k R g))))

/-- `ρ : Gal(𝔽_9/𝔽_3) → Aut(𝔾_m, T, B, ∅)`, the Frobenius acting by inversion. -/
def u1Rho : (GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2) →* (gmPinning (ZMod 3)).pinnedAut :=
  orderTwoHom card_gal_galoisField_three_two (gmInvPinned (ZMod 3))
    (gmInvPinned_mul_self (ZMod 3))

/-- Example: the quasisplit datum of the unitary group `U(1)` over `𝔽_3`: the pinned split torus
`𝔾_m = Spec 𝔽_3[ℤ]` (no roots), `E = 𝔽_9`, `ρ` sending the Frobenius to inversion (a pinned
automorphism of a torus with no roots); the Galois action is nontrivial
(`u1Datum3_rho_ne_one`). -/
def u1Datum3 : QuasiSplitDatum (ZMod 3) where
  Hopf := AddMonoidAlgebra (ZMod 3) ℤ
  κ := Empty
  X := ℤ
  Y := ℤ
  split := LGroupGeometricSanity.splitTorus (ZMod 3)
  pinning := gmPinning (ZMod 3)
  E := GaloisField 3 2
  ρ := u1Rho

/-- The unit `t ∈ 𝔽_3[ℤ]ˣ`, the generator. -/
def laurentGen : (AddMonoidAlgebra (ZMod 3) ℤ)ˣ where
  val := AddMonoidAlgebra.single 1 1
  inv := AddMonoidAlgebra.single (-1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl

/-- The Galois action of the `U(1)` datum is nontrivial: `ρ(Frob)` is inversion, not the identity
(it moves the point `t` of `𝔾_m(𝔽_3[t, t⁻¹])`).
Catalogue: nt-def-quasisplit-inner-form. -/
theorem u1Datum3_rho_ne_one : u1Datum3.ρ ≠ 1 := by
  intro h
  obtain ⟨σ, hσ, -⟩ := (Nat.card_eq_two_iff' (1 : GaloisField 3 2 ≃ₐ[ZMod 3] GaloisField 3 2)).mp
    card_gal_galoisField_three_two
  have h1 : gmInvPinned (ZMod 3) = 1 := by
    rw [← orderTwoHom_apply card_gal_galoisField_three_two _ (gmInvPinned_mul_self (ZMod 3)) hσ]
    exact DFunLike.congr_fun h σ
  let R := CommAlgCat.of (ZMod 3) (AddMonoidAlgebra (ZMod 3) ℤ)
  have h2 := congrArg (fun a : (gmPinning (ZMod 3)).pinnedAut =>
    evalPt (ZMod 3) R ((a.1.hom.app R).hom (ptEquiv (ZMod 3) R laurentGen))) h1
  change evalPt (ZMod 3) R (invApp (ZMod 3) R _) = evalPt (ZMod 3) R (ptEquiv (ZMod 3) R _) at h2
  rw [evalPt_invApp, evalPt_ptEquiv] at h2
  have h3 := congrArg Units.val h2
  change AddMonoidAlgebra.single (-1 : ℤ) (1 : ZMod 3) = AddMonoidAlgebra.single 1 1 at h3
  exact absurd ((AddMonoidAlgebra.single_left_inj one_ne_zero).mp h3) (by decide)

end U1

variable (p : ℕ) [Fact p.Prime]

/-- The quasisplit datum of split `𝔾_m` over `𝔽_p`: the pinned split torus `Spec 𝔽_p[ℤ]`
(no roots, `X = Y = ℤ`), `E = 𝔽_p`, `ρ = 1`. -/
def gmDatum : QuasiSplitDatum (ZMod p) where
  Hopf := AddMonoidAlgebra (ZMod p) ℤ
  κ := Empty
  X := ℤ
  Y := ℤ
  split := LGroupGeometricSanity.splitTorus (ZMod p)
  pinning := gmPinning (ZMod p)
  E := ZMod p
  ρ := rhoOne (ZMod p)

/-- Degenerate witness: the quasisplit datum of split `𝔾_m` over `𝔽_3`: the pinned split torus
`Spec 𝔽_3[ℤ]` (no roots), `E = 𝔽_3`, `ρ = 1` (no Galois twist; the model is `u1Datum3`). -/
def gmDatum3 : QuasiSplitDatum (ZMod 3) := gmDatum 3

/-- `𝔾_m` over `𝔽_p` is quasisplit (it is the quasi-split form of the split torus).
Catalogue: nt-def-quasisplit-inner-form. -/
theorem isQuasiSplit_multiplicativeGroup :
    AlgebraicGroup.IsQuasiSplit (AffineGroupScheme.multiplicativeGroup (ZMod p)) :=
  ⟨gmDatum p, ⟨gmIso (ZMod p)⟩⟩

/-- `^L 𝔾_m = ℂˣ × Γ`: `Ĝ = 𝔾_m` over `ℂ` (root datum `(ℤ, ℤ)`, no roots), trivial `Γ`-action,
based at the empty base. -/
def gmBasedLGroupDatum (Γ : Type) [Group Γ] [TopologicalSpace Γ] :
    RootPairing.BasedLGroupDatum (LGroupGeometricSanity.emptyPairing ℤ)
      (LGroupGeometricSanity.emptyBase ℤ)
      (1 : Γ →* (LGroupGeometricSanity.emptyPairing ℤ).Aut) where
  Hopf := AddMonoidAlgebra ℂ ℤ
  dualGroup := LGroupGeometricSanity.splitTorus ℂ
  dualEquiv := LGroupGeometricSanity.torusEquivFlip
  pinning := gmPinning ℂ
  action := 1
  isPinnedAut _ := by
    refine ⟨fun _ t => ?_, Equiv.refl _, fun i => i.1.elim⟩
    change torusPoint _ t = torusPoint _ _
    refine congrArg _ (MonoidHom.ext fun y => congrArg t ?_)
    change y = Multiplicative.ofAdd ((RootPairing.Equiv.weightEquiv _ _
      LGroupGeometricSanity.torusEquivFlip).symm (RootPairing.Equiv.coweightEquiv _ _
        (1 : (LGroupGeometricSanity.emptyPairing ℤ).Aut)
        ((RootPairing.Equiv.weightEquiv _ _ LGroupGeometricSanity.torusEquivFlip) y.toAdd)))
    exact (congrArg Multiplicative.ofAdd ((RootPairing.Equiv.weightEquiv _ _
      LGroupGeometricSanity.torusEquivFlip).symm_apply_apply y.toAdd)).symm
  action_rootPoint _ i := i.1.elim
  isOpen_ker := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
  isBased i := i.elim

/-- `Res_{k/k} 𝔾_m → 𝔾_m`, `(k ⊗ A)ˣ ≅ Aˣ`. -/
def gmEmbed (k : Type) [Field k] :
    AlgebraicTorus.inducedTorus (fun _ : PUnit => k) ⋙ forget₂ CommGrpCat GrpCat ⟶
      AffineGroupScheme.multiplicativeGroup k where
  app A := GrpCat.ofHom ((Units.map (Algebra.TensorProduct.lid k A).toMonoidHom).comp
    (Pi.evalMonoidHom (fun _ : PUnit => (k ⊗[k] A)ˣ) PUnit.unit))
  naturality A B f := by
    ext x
    apply Units.ext
    change Algebra.TensorProduct.lid k B (Algebra.TensorProduct.map (AlgHom.id k k) f.hom
      ((x PUnit.unit : (k ⊗[k] A)ˣ) : k ⊗[k] A)) =
        f.hom (Algebra.TensorProduct.lid k A ((x PUnit.unit : (k ⊗[k] A)ˣ) : k ⊗[k] A))
    induction ((x PUnit.unit : (k ⊗[k] A)ˣ) : k ⊗[k] A) using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Algebra.smul_def]
    | add a b ha hb => simp only [map_add, ha, hb]

/-- `𝔾_m → 𝔾_m¹`, `u ↦ (u)`. -/
def gmToTorus (k : Type) [Field k] :
    AffineGroupScheme.multiplicativeGroup k ⟶
      NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic.torusG k 1 where
  app _ := GrpCat.ofHom (Pi.constMonoidHom _ _)
  naturality _ _ _ := by ext; rfl

section Padic

open NT.Witnesses.AlgebraicGeometry.Shimura.Datum.Adelic

/-- `ℚ_p` is a nonarchimedean local field. -/
instance factIsNonarchimedeanPadic : Fact (IsLocalField.IsNonarchimedean ℚ_[p]) :=
  ⟨isNonarchimedean_padic p⟩

/-- The unramified quadratic character `x ↦ (-1)^{v_p(x)}` of `ℚ_p`, extended by `1` at `0`. -/
def padicSign (x : ℚ_[p]) : ℂˣ := (-1 : ℂˣ) ^ x.valuation

/-- The unramified quadratic character `ℚ_pˣ → ℂˣ`, `x ↦ (-1)^{v_p(x)}`. -/
def padicSignChar : ℚ_[p]ˣ →* ℂˣ where
  toFun x := padicSign p x
  map_one' := by simp only [padicSign, Units.val_one, Padic.valuation_one, zpow_zero]
  map_mul' x y := by
    simp only [padicSign, Units.val_mul, Padic.valuation_mul x.ne_zero y.ne_zero, zpow_add]

theorem padicSign_eventuallyEq {x : ℚ_[p]} (hx : x ≠ 0) :
    padicSign p =ᶠ[nhds x] fun _ => padicSign p x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hn : ‖y‖ = ‖x‖ := Padic.norm_eq_of_norm_sub_lt_right hy
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hn ▸ hpos)
  rw [Padic.norm_eq_zpow_neg_valuation hy0, Padic.norm_eq_zpow_neg_valuation hx] at hn
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [padicSign, neg_inj.mp (zpow_right_injective₀ (by linarith) hp.ne' hn)]

/-- The coordinate `x ↦ x ∈ A` of `Res_{k/k} 𝔾_m(A) = (k ⊗ A)ˣ`, a natural map into `𝔸¹`. -/
def resGmCoord (k : Type) [Field k] :
    AlgebraicTorus.inducedTorus (fun _ : PUnit => k) ⋙ forget CommGrpCat ⟶
      forget (CommAlgCat.{0} k) where
  app A := TypeCat.ofHom fun x => ((show (A : Type)ˣ from ((gmEmbed k).app A).hom x) : A)
  naturality A B f := by
    ext x
    exact congrArg Units.val (congrArg (fun φ => φ.hom x) ((gmEmbed k).naturality f))

end Padic

end AlgebraicGroup.KGroup.Sanity
