import Canon.Lemmas.ComplementaryLemmas.HeckeBimodule
import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.AutCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalCategory.MonoidalLeftAction

namespace Representation.AutCategorySanity

/-- The character `n ↦ c^n` of `ℤ` (written multiplicatively) on `ℚ`. -/
def powRep (c : ℚ) (hc : c ≠ 0) : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := (c ^ n.toAdd) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [zpow_add₀ hc, mul_comm]

/-- `(mk a).out = a` in `G ⧸ ⊥`. -/
theorem out_mk_bot {G : Type*} [Group G] (a : G) :
    Quotient.out (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G)) = a := by
  have h := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk a : G ⧸ (⊥ : Subgroup G)))
  rwa [Subgroup.mem_bot, inv_mul_eq_one] at h

/-- The indicator of `n = 1` on `ℤ` (written multiplicatively). -/
def deltaOne (g : Multiplicative ℤ) : ℚ := if g = Multiplicative.ofAdd 1 then 1 else 0

/-- For `ρ(n) = 2ⁿ` on `ℚ` and `K = 1`, the Hecke character takes the value `2` on the indicator
of `n = 1`: `f ⋆ v = ∫ f(g) g·v dg` weights `ρ(g)`, not `ρ(g)⁻¹` nor `1`.
Catalogue: rt-def-hecke-eigenvalue-satake-parameter. -/
theorem isSphericalCharacter_powRep_two (φ : (Multiplicative ℤ → ℚ) → ℚ)
    (h : (powRep 2 two_ne_zero).IsSphericalCharacter ⊥ φ) : φ deltaOne = 2 := by
  obtain ⟨v, -, hv, hφ⟩ := h
  have hne : ∀ q : Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)),
      q ≠ QuotientGroup.mk (Multiplicative.ofAdd 1) → deltaOne (Quotient.out q) = 0 := by
    intro q hq
    refine if_neg fun h' => hq ?_
    rw [← QuotientGroup.out_eq' q, h']
  have key := hφ deltaOne (fun a ha g => by rw [Subgroup.mem_bot.1 ha, one_mul])
    (fun a ha g => by rw [Subgroup.mem_bot.1 ha, mul_one])
    ((Set.finite_singleton (QuotientGroup.mk (Multiplicative.ofAdd 1) :
      Multiplicative ℤ ⧸ (⊥ : Subgroup (Multiplicative ℤ)))).subset fun q hq =>
        Set.mem_singleton_iff.2 (by_contra fun h' => hq (hne q h')))
  rw [sphericalHeckeAction, finsum_eq_single _ (QuotientGroup.mk (Multiplicative.ofAdd 1))
    (fun q hq => by rw [hne q hq, zero_smul]), out_mk_bot] at key
  simp only [deltaOne, if_pos, one_smul, powRep, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    zpow_one, LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul] at key
  exact (mul_right_cancel₀ hv key).symm

/-- `vol K = 1`: for the trivial representation of `ℤ/2` and `K = G`, the Hecke character is
`1` on the unit `1_K` of the Hecke algebra (a sum over `G` rather than `G/K` would give `2`).
Catalogue: rt-def-hecke-eigenvalue-satake-parameter. -/
theorem isSphericalCharacter_trivial_one (φ : (Multiplicative (ZMod 2) → ℚ) → ℚ)
    (h : (Representation.trivial ℚ (Multiplicative (ZMod 2)) ℚ).IsSphericalCharacter ⊤ φ) :
    φ (fun _ => 1) = 1 := by
  have := QuotientGroup.subsingleton_quotient_top (G := Multiplicative (ZMod 2))
  obtain ⟨v, -, hv, hφ⟩ := h
  have key := hφ (fun _ => 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    Set.subsingleton_of_subsingleton.finite
  rw [sphericalHeckeAction, finsum_eq_single _ (QuotientGroup.mk 1)
    (fun q hq => absurd (Subsingleton.elim q _) hq)] at key
  simp only [one_smul, Representation.trivial, MonoidHom.one_apply, Module.End.one_apply,
    smul_eq_mul] at key
  exact (mul_right_cancel₀ hv ((one_mul v).trans key)).symm

/-- The character `n ↦ (-1)ⁿ` with `K = ℤ` has no Hecke character: it has no nonzero `K`-fixed
vector (it is ramified).
Catalogue: rt-def-hecke-eigenvalue-satake-parameter. -/
theorem not_isSphericalCharacter_sign (φ : (Multiplicative ℤ → ℚ) → ℚ) :
    ¬ (powRep (-1) (by norm_num)).IsSphericalCharacter ⊤ φ := by
  rintro ⟨v, hvK, hv, -⟩
  have h := (mem_invariants _ v).1 hvK ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
  simp only [powRep, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one, LinearMap.smul_apply,
    LinearMap.id_coe, id_eq, smul_eq_mul, neg_one_mul] at h
  exact hv (by linarith)

end Representation.AutCategorySanity

namespace CategoryTheory.ShriekSheafFormalism.AutCategorySanity

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) {R : Type u₂} [Category.{v₂} R] [MonoidalCategory R] {Bun X : C}
  {H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)} {VE : R ⥤ F.D X} [VE.Monoidal] {Φ : F.HeckeFusion H}

open MonoidalRightAction in
/-- The fusion through the action of `Rep(^LG)` on `D(X × Bun)`. -/
theorem fusion_hom_app (Φ : F.HeckeFusion H) (V W : R) (M : F.D Bun) : letI := Φ.action
    (Φ.fusion V W).hom.app M = (Φ.iso.hom.app (V ⊗ W)).app M ≫
      (αᵣ ((F.pull (snd X Bun)).obj M) V W).hom ≫ (Φ.iso.inv.app V).app M ⊵ᵣ W :=
  congrArg (_ ≫ _ ≫ ·) (Category.id_comp _)

section Action

open MonoidalRightAction

variable {D : Type*} [Category D] [MonoidalRightAction R D] {P : D}

/-- Naturality of `P ⊙ᵣ (V ⊗ W) ≅ (P ⊙ᵣ V) ⊙ᵣ W`, with the ends replaced by isomorphic
objects. -/
theorem action_naturality {V V' W W' : R} (f : V ⟶ V') (g : W ⟶ W') {a a' b b' : D}
    (p : a ⟶ P ⊙ᵣ (V ⊗ W)) (p' : a' ⟶ P ⊙ᵣ (V' ⊗ W')) (t : a ⟶ a')
    (ht : t ≫ p' = p ≫ P ⊴ᵣ (f ⊗ₘ g)) (q : b ≅ P ⊙ᵣ V) (q' : b' ≅ P ⊙ᵣ V') (s : b ⟶ b')
    (hs : s ≫ q'.hom = q.hom ≫ P ⊴ᵣ f) :
    t ≫ p' ≫ (αᵣ P V' W').hom ≫ q'.inv ⊵ᵣ W' =
      (p ≫ (αᵣ P V W).hom ≫ q.inv ⊵ᵣ W) ≫ s ⊵ᵣ W ≫ b' ⊴ᵣ g := by
  have h := actionAssocIso_hom_naturality (𝟙 P) f g
  rw [MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom] at h
  have hs' : q.inv ≫ s = P ⊴ᵣ f ≫ q'.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hs, Iso.hom_inv_id, Category.comp_id]
  rw [reassoc_of% ht, reassoc_of% h, MonoidalRightAction.actionHom_def]
  simp only [Category.assoc]
  rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hs',
    MonoidalRightAction.comp_actionHomLeft_assoc, MonoidalRightAction.action_exchange]

/-- The pentagon of an action, with the ends replaced by isomorphic objects. -/
theorem action_pentagon {U V W : R} {a a' b c : D} (p : a ⟶ P ⊙ᵣ ((U ⊗ V) ⊗ W))
    (p' : a' ⟶ P ⊙ᵣ (U ⊗ V ⊗ W)) (t : a ⟶ a') (ht : t ≫ p' = p ≫ P ⊴ᵣ (α_ U V W).hom)
    (q : b ≅ P ⊙ᵣ U) (r : c ≅ P ⊙ᵣ (U ⊗ V)) :
    t ≫ (p' ≫ (αᵣ P U (V ⊗ W)).hom ≫ q.inv ⊵ᵣ (V ⊗ W)) ≫ (αᵣ b V W).hom =
      (p ≫ (αᵣ P (U ⊗ V) W).hom ≫ r.inv ⊵ᵣ W) ≫
        (r.hom ≫ (αᵣ P U V).hom ≫ q.inv ⊵ᵣ V) ⊵ᵣ W := by
  simp only [Category.assoc]
  rw [reassoc_of% ht, actionHomLeft_tensor]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% actionHom_associator U V W P, ← MonoidalRightAction.comp_actionHomLeft r.inv,
    Iso.inv_hom_id_assoc, MonoidalRightAction.comp_actionHomLeft]

end Action

open MonoidalRightAction in
/-- Characterisation: the fusion `H_{V ⊗ W} ≅ Δ^*(H_W ⊠ id_X) ∘ H_V` is natural in `V` and `W`.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
theorem fusion_naturality (Φ : F.HeckeFusion H) {V V' W W' : R} (f : V ⟶ V') (g : W ⟶ W')
    (M : F.D Bun) : (H.map (f ⊗ₘ g)).app M ≫ (Φ.fusion V' W').hom.app M =
      (Φ.fusion V W).hom.app M ≫ (Φ.rel.obj W).map ((H.map f).app M) ≫
        (Φ.rel.map g).app ((H.obj V').obj M) := by
  let := Φ.action
  rw [fusion_hom_app, fusion_hom_app]
  exact action_naturality f g _ _ _ (NatTrans.congr_app (Φ.iso.hom.naturality (f ⊗ₘ g)) M)
    ((Φ.iso.app V).app M) ((Φ.iso.app V').app M) _ (NatTrans.congr_app (Φ.iso.hom.naturality f) M)

open MonoidalRightAction in
/-- Characterisation: the fusion is associative. The Hecke functors relative over `X` compose like
the tensor products in `Rep(^LG)`, by an isomorphism that carries the fusion of `U` with `V ⊗ W` to
that of `U ⊗ V` with `W`.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
theorem exists_fusion_assoc (Φ : F.HeckeFusion H) (V W : R) :
    ∃ r : Φ.rel.obj (V ⊗ W) ≅ Φ.rel.obj V ⋙ Φ.rel.obj W, ∀ (U : R) (M : F.D Bun),
      (H.map (α_ U V W).hom).app M ≫ (Φ.fusion U (V ⊗ W)).hom.app M ≫
          r.hom.app ((H.obj U).obj M) =
        (Φ.fusion (U ⊗ V) W).hom.app M ≫ (Φ.rel.obj W).map ((Φ.fusion U V).hom.app M) := by
  let := Φ.action
  refine ⟨ComplementaryLemmas.HeckeFusion.relTensor Φ V W, fun U M => ?_⟩
  rw [fusion_hom_app, fusion_hom_app, fusion_hom_app]
  exact action_pentagon _ _ _ (NatTrans.congr_app (Φ.iso.hom.naturality (α_ U V W).hom) M)
    ((Φ.iso.app U).app M) ((Φ.iso.app (U ⊗ V)).app M)

open AutE

/-- A morphism of `Aut_E` whose underlying map is the identity forces equal objects: the `ı_V`
are data that morphisms must respect.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
theorem eq_of_hom_eq_eqToHom {A B : AutE F H VE Φ} (h : A.obj = B.obj) (f : A ⟶ B)
    (hf : Hom.hom f = eqToHom h) : A = B := by
  obtain ⟨M, ι, hι⟩ := A
  obtain ⟨M', ι', hι'⟩ := B
  obtain rfl : M = M' := h
  obtain rfl : ι = ι' := by
    ext V
    have h' := Hom.comm f V
    rw [hf, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id] at h'
    exact h'.symm
  rfl

/-- Tensor compatibility determines `ı_{V ⊗ W}` from `ı_V` and `ı_W`: if `eqToHom e : M = M'`
intertwines `ı` and `ı'` at `V` and at `W`, it intertwines them at `V ⊗ W`.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
theorem iso_hom_app_tensor_eq_of_eqToHom (A B : AutE F H VE Φ) (e : A.obj = B.obj)
    (V W : R)
    (hV : A.iso.hom.app V = (H.obj V).map (eqToHom e) ≫ B.iso.hom.app V ≫
      ((F.eigenKernel.obj VE).map (eqToHom e.symm)).app V)
    (hW : A.iso.hom.app W = (H.obj W).map (eqToHom e) ≫ B.iso.hom.app W ≫
      ((F.eigenKernel.obj VE).map (eqToHom e.symm)).app W) :
    A.iso.hom.app (V ⊗ W) = (H.obj (V ⊗ W)).map (eqToHom e) ≫ B.iso.hom.app (V ⊗ W) ≫
      ((F.eigenKernel.obj VE).map (eqToHom e.symm)).app (V ⊗ W) := by
  obtain ⟨M, ι, h⟩ := A
  obtain ⟨M', ι', h'⟩ := B
  obtain rfl : M = M' := e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id] at hV hW ⊢
  rw [h V W, h' V W, hV, hW]

/-- The Hecke functors `H_V(M) = V^E ⊠ M`. -/
def trivialHecke (VE : R ⥤ F.D X) : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun) :=
  VE ⋙ F.pull (fst X Bun) ⋙ curriedTensor (F.D (X ⊗ Bun)) ⋙
    (Functor.whiskeringLeft _ _ _).obj (F.pull (snd X Bun))

/-- The identity eigen-structure for `trivialHecke`. -/
def trivialEigen (VE : R ⥤ F.D X) (M : F.D Bun) :
    (trivialHecke F VE).flip.obj M ≅ (F.eigenKernel.obj VE).obj M :=
  Iso.refl _

/-- For the Hecke functors `H_V(M) = V^E ⊠ M`, every map of sheaves between eigensheaves with
`ı = id` is a morphism of `Aut_E`: the compatibility asks exactly `ı' ∘ H_V(u) = (V^E ⊠ u) ∘ ı`.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
theorem exists_hom_trivialHecke {Ψ : F.HeckeFusion (trivialHecke (Bun := Bun) F VE)}
    (A B : AutE F (trivialHecke (Bun := Bun) F VE) VE Ψ)
    (hA : A.iso = trivialEigen F VE A.obj) (hB : B.iso = trivialEigen F VE B.obj)
    (u : A.obj ⟶ B.obj) :
    ∃ f : A ⟶ B, Hom.hom f = u :=
  ⟨Hom.mk u fun V => by
    rw [hA, hB]
    exact (Category.comp_id _).trans (Category.id_comp _).symm, rfl⟩

section Model

open Limits

/-- Sheaves of `ℚ`-vector spaces on the discrete space `X`. -/
abbrev Sh (X : Type) : Type 1 := Discrete (ULift.{1} X) ⥤ ModuleCat.{0} ℚ

/-- The map of index categories induced by `f : X → Y`. -/
def pullIdx {X Y : Type} (f : X → Y) : Discrete (ULift.{1} X) ⥤ Discrete (ULift.{1} Y) :=
  Discrete.functor fun x => ⟨⟨f x.down⟩⟩

/-- `f^*M = M ∘ f`. -/
abbrev shPull {X Y : Type} (f : X → Y) : Sh Y ⥤ Sh X :=
  (Functor.whiskeringLeft _ _ _).obj (pullIdx f)

/-- `(f_!M)_y = ⊕_{f x = y} M_x`. -/
def shPush {X Y : Type} (f : X → Y) : Sh X ⥤ Sh Y where
  obj M := Discrete.functor fun y => ∐ fun x : {x : X // f x = y.down} => M.obj ⟨⟨x.1⟩⟩
  map α := Discrete.natTrans fun y => Limits.Sigma.map fun x => α.app ⟨⟨x.1⟩⟩
  map_id M := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.id_app, Sigma.map_id, Discrete.natTrans_app,
        Category.comp_id]
  map_comp α β := by
    ext y : 2
    exact Sigma.hom_ext _ _ fun x => by
      simp only [Discrete.functor_obj_eq_as, NatTrans.comp_app, Discrete.natTrans_app, Sigma.ι_map,
        Category.assoc, Sigma.ι_map_assoc]

/-- The identity shift (only the heart of `D(X)` is modelled). -/
def trivialShift (X : Type) : ShiftMkCore (Sh X) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := (Functor.leftUnitor _).symm
  assoc_hom_app _ _ _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      Functor.id_map, Category.comp_id, eqToHom_refl]
  zero_add_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Functor.id_map, Category.comp_id]
  add_zero_hom_app _ _ := by
    simp only [Functor.id_obj, Functor.comp_obj, Iso.symm_hom, Functor.leftUnitor_inv_app,
      eqToHom_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id]

/-- `(𝟙_! M)_y = ⊕_{x = y} M_x ≅ M_y`. -/
def pushIdIso {X : Type} (M : Sh X) (y : X) :
    ∐ (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ≅ M.obj ⟨⟨y⟩⟩ where
  hom := Limits.Sigma.desc fun x => M.map (Discrete.eqToHom (ULift.ext _ _ x.2))
  inv := Sigma.ι (fun x : {x : X // x = y} => M.obj ⟨⟨x.1⟩⟩) ⟨y, rfl⟩
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    subst hx
    rw [Sigma.ι_desc_assoc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id,
      Category.id_comp, Category.comp_id]
  inv_hom_id := by
    rw [Sigma.ι_desc, show Discrete.eqToHom _ = 𝟙 _ from Subsingleton.elim _ _, M.map_id]

/-- Naturality of `pushIdIso`. -/
lemma pushIdIso_inv_naturality {X : Type} {M N : Sh X} (α : M ⟶ N) (y : X) :
    α.app ⟨⟨y⟩⟩ ≫ (pushIdIso N y).inv =
      (pushIdIso M y).inv ≫ ((shPush fun x : X => x).map α).app ⟨⟨y⟩⟩ := by
  simp only [pushIdIso, shPush, Discrete.natTrans_app]
  exact (Sigma.ι_map (fun x : {x : X // x = y} => α.app ⟨⟨x.1⟩⟩) ⟨y, rfl⟩).symm

/-- The sheaf formalism of sheaves of `ℚ`-vector spaces on discrete spaces. -/
def shModel : ShriekSheafFormalism.{1} (Type) where
  D X := Sh X
  hasShift X := hasShiftMk _ _ (trivialShift X)
  pull f := shPull fun x => f x
  pushShriek f := shPush fun x => f x
  pullId X := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pullComp f g := NatIso.ofComponents (fun M => Discrete.natIso fun _ => Iso.refl _)
  pushShriekId X := (NatIso.ofComponents
    (fun M => Discrete.natIso fun y => (pushIdIso M y.as.down).symm)
    (fun α => by
      ext y : 2
      exact pushIdIso_inv_naturality α y.as.down)).symm

/-- The points of the curve, the three rational points of `ℙ¹` over `𝔽₂`. -/
abbrev Pts : Type := Fin 3

/-- `Bun_{𝔾_m}(ℙ¹) = Pic(ℙ¹) ≃ ℤ`, by the degree. -/
abbrev Pic : Type := ℤ

/-- The characters `n ∈ ℤ` of `^LG = 𝔾_m`, `⊗` the addition of characters. -/
abbrev Chars : Type := Discrete ℤ

/-- The Hecke functors `(H_n M)(x, L) = M(L(n x))`: on degrees, `M(d + n)`. -/
def hecke : Chars ⥤ shModel.D Pic ⥤ shModel.D (Pts ⊗ Pic) :=
  Discrete.functor fun n => shPull fun p : Pts × ℤ => p.2 + n

/-- The modification at the same point: `(x, d) ↦ (x, d + W)`. -/
def modify : Chars ⥤ Discrete (ULift.{1} (Pts × ℤ)) ⥤ Discrete (ULift.{1} (Pts × ℤ)) :=
  Discrete.functor fun n => pullIdx fun p : Pts × ℤ => (p.1, p.2 + n)

/-- Functors into a discrete category are determined by their values on objects. -/
lemma discrete_functor_ext {A B : Type*} [Category A] {I J : A ⥤ Discrete B}
    (h : ∀ x, I.obj x = J.obj x) : I = J :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The modification of degree `0` is the identity. -/
lemma modify_zero : modify.obj (𝟙_ Chars) = 𝟭 _ :=
  discrete_functor_ext fun x => by
    show (⟨⟨(x.as.down.1, x.as.down.2 + 0)⟩⟩ : Discrete (ULift.{1} (Pts × ℤ))) = x
    rw [add_zero]

/-- `d + (V + W) = (d + W) + V` on index categories. -/
lemma modify_add (V W : Chars) : modify.obj (V ⊗ W) = modify.obj W ⋙ modify.obj V :=
  discrete_functor_ext fun x => by
    show (⟨⟨(x.as.down.1, x.as.down.2 + (V.as + W.as))⟩⟩ : Discrete (ULift.{1} (Pts × ℤ))) =
      ⟨⟨(x.as.down.1, x.as.down.2 + W.as + V.as)⟩⟩
    rw [add_comm V.as W.as, add_assoc]

open ComplementaryLemmas.HeckeFusion in
/-- The fusion data of the Hecke functors of `𝔾_m` on `ℙ¹` (`Bun = Pic(ℙ¹) ≃ ℤ`, `X = ℙ¹(𝔽₂)`,
`H_n M = M(· + n)`): the characters act on the sheaves on `X × Bun` by modification at the same
point, which commutes with the sheaves on `X` (the modification does not move `x`).
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def heckeFusion : shModel.HeckeFusion hecke where
  action := reindexAction modify (eqToIso modify_zero) fun V W => eqToIso (modify_add V W)
  bimodule := reindexBimodule (V := ModuleCat.{0} ℚ) modify (eqToIso modify_zero)
    (fun V W => eqToIso (modify_add V W)) (pullIdx (_root_.Prod.fst : Pts × ℤ → Pts)) fun _ =>
      Discrete.natIso fun _ => Iso.refl _
  iso := Discrete.natIso fun _ => Iso.refl _

/-- The trivial `𝔾_m`-local system, `V_n^E = ℚ` on `X` for every character `n`. -/
def trivialLocSys : Chars ⥤ shModel.D Pts :=
  (Functor.const Chars).obj (𝟙_ (Sh Pts))

/-- `V ↦ V^E` is monoidal for the trivial local system, `ℚ ⊗ ℚ ≅ ℚ` by the unitor. -/
instance trivialLocSysMonoidal : trivialLocSys.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := λ_ (𝟙_ (shModel.D Pts))
      μIso_hom_natural_left _ _ := by
        change 𝟙 (𝟙_ (shModel.D Pts)) ▷ 𝟙_ (shModel.D Pts) ≫ (λ_ (𝟙_ (shModel.D Pts))).hom =
          (λ_ (𝟙_ (shModel.D Pts))).hom ≫ 𝟙 _
        simp
      μIso_hom_natural_right _ _ := by
        change 𝟙_ (shModel.D Pts) ◁ 𝟙 (𝟙_ (shModel.D Pts)) ≫ (λ_ (𝟙_ (shModel.D Pts))).hom =
          (λ_ (𝟙_ (shModel.D Pts))).hom ≫ 𝟙 _
        simp
      associativity _ _ _ := by
        change (λ_ (𝟙_ (shModel.D Pts))).hom ▷ 𝟙_ (shModel.D Pts) ≫
            (λ_ (𝟙_ (shModel.D Pts))).hom ≫ 𝟙 _ ≫ 𝟙 _ =
          (α_ (𝟙_ (shModel.D Pts)) (𝟙_ (shModel.D Pts)) (𝟙_ (shModel.D Pts))).hom ≫
            𝟙_ (shModel.D Pts) ◁ (λ_ (𝟙_ (shModel.D Pts))).hom ≫ (λ_ (𝟙_ (shModel.D Pts))).hom
        monoidal
      left_unitality _ := by
        change (λ_ (𝟙_ (shModel.D Pts))).hom =
          𝟙 (𝟙_ (shModel.D Pts)) ▷ 𝟙_ (shModel.D Pts) ≫ (λ_ (𝟙_ (shModel.D Pts))).hom ≫ 𝟙 _
        simp
      right_unitality _ := by
        change (ρ_ (𝟙_ (shModel.D Pts))).hom =
          𝟙_ (shModel.D Pts) ◁ 𝟙 (𝟙_ (shModel.D Pts)) ≫ (λ_ (𝟙_ (shModel.D Pts))).hom ≫ 𝟙 _
        simp [unitors_equal] }

set_option quotPrecheck false in
/-- The unit `ℚ` of `ModuleCat ℚ`. -/
local notation "𝐐" => 𝟙_ (ModuleCat.{0} ℚ)

/-- Multiplication by a unit `u` on `X`. -/
def unitSmulIso (u : ℚˣ) (X : ModuleCat.{0} ℚ) : X ≅ X where
  hom := (u : ℚ) • 𝟙 X
  inv := ((u⁻¹ : ℚˣ) : ℚ) • 𝟙 X
  hom_inv_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul, Units.inv_mul, one_smul]
  inv_hom_id := by
    simp only [Linear.comp_smul, Category.comp_id, smul_smul, Units.mul_inv, one_smul]

/-- `ı_n = c_n λ⁻¹ : ℚ ≅ ℚ ⊠ ℚ` on the constant sheaf `ℚ` of `Pic(ℙ¹)`, in the
`𝔾_m`-on-`ℙ¹` model above. -/
def scaledIota (c : ℤ → ℚˣ) : hecke.flip.obj (𝟙_ (Sh Pic)) ≅
    (shModel.eigenKernel.obj trivialLocSys).obj (𝟙_ (Sh Pic)) :=
  Discrete.natIso fun n => Discrete.natIso fun _ =>
    unitSmulIso (c n.as) _ ≪≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).symm

/-- The composite `λ⁻¹ ≫ (ℚ ◁ λ⁻¹) ≫ α⁻¹ ≫ (λ ▷ ℚ)` is `λ⁻¹`. -/
theorem leftUnitor_inv_whisker_comp :
    (λ_ 𝐐).inv ≫ 𝐐 ◁ (λ_ 𝐐).inv ≫ (α_ 𝐐 𝐐 𝐐).inv ≫ (λ_ 𝐐).hom ▷ 𝐐 = (λ_ 𝐐).inv := by
  monoidal

/-- `a • 𝟙 = b • 𝟙` on `ℚ` forces `a = b`. -/
theorem eq_of_smul_id_eq {a b : ℚ} (h : a • 𝟙 𝐐 = b • 𝟙 𝐐) : a = b := by
  simpa using congrArg (fun f : 𝐐 ⟶ 𝐐 => f.hom (1 : ℚ)) h

/-- The shape of `iso_tensor`, on the `𝔾_m`-on-`ℙ¹` model (`Bun = Pic(ℙ¹) ≃ ℤ`, `E`
trivial, fusion `d + (V + W) = (d + W) + V`): the constant sheaf `ℚ` with `ı_n = c_n λ⁻¹` is an
object of `Aut_E` iff `c_{m + n} = c_m c_n`. So `ı_{V ⊗ W}` is the product of `ı_V` and `ı_W`, and
the naive category (any `ı`, e.g. `c_n = 2`) is excluded.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
theorem exists_const_scaledIota_iff (c : ℤ → ℚˣ) :
    (∃ A : AutE shModel hecke trivialLocSys heckeFusion,
      (⟨A.obj, A.iso⟩ : Σ M : shModel.D Pic,
        hecke.flip.obj M ≅ (shModel.eigenKernel.obj trivialLocSys).obj M) =
        ⟨𝟙_ (Sh Pic), scaledIota c⟩) ↔ ∀ m n, c (m + n) = c m * c n := by
  have hform : ∀ m n : ℤ, ((c (m + n) : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv =
      (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (((c m : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ (𝟙 𝐐 ▷ 𝐐 ≫ 𝐐 ◁ 𝟙 𝐐) ≫
        𝐐 ◁ (((c n : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ (α_ 𝐐 𝐐 𝐐).inv ≫ (𝟙 _ ≫ (λ_ 𝐐).hom) ▷ 𝐐 ↔
          c (m + n) = c m * c n := by
    intro m n
    simp only [Category.id_comp, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, smul_smul, leftUnitor_inv_whisker_comp]
    refine ⟨fun h => Units.ext ?_, fun h => by rw [h, Units.val_mul, mul_comm]⟩
    have h' := congrArg (· ≫ (λ_ 𝐐).hom) h
    simp only [Linear.smul_comp, Iso.inv_hom_id] at h'
    rw [Units.val_mul, mul_comm]
    exact eq_of_smul_id_eq h'
  constructor
  · rintro ⟨⟨M, ι, h⟩, hA⟩ m n
    cases hA
    exact (hform m n).1 (congrArg (fun t => NatTrans.app t ⟨⟨((0 : Fin 3), (0 : ℤ))⟩⟩)
      (h ⟨m⟩ ⟨n⟩))
  · intro hc
    refine ⟨⟨𝟙_ (Sh Pic), scaledIota c, fun V W => ?_⟩, rfl⟩
    refine NatTrans.ext (funext fun x => ?_)
    exact (hform V.as W.as).2 (hc V.as W.as)

/-- The constant sheaf `ℚ` on `Pic(ℙ¹)`, the Hecke eigensheaf of `𝔾_m` on `ℙ¹` with the trivial
eigenvalue: `ı_n = λ⁻¹ : H_n(ℚ) = ℚ ≅ ℚ ⊠ ℚ`, compatibly with the fusion
`H_{V + W} ≅ Δ^*(H_W ⊠ id) ∘ H_V`.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def constAutE : AutE shModel hecke trivialLocSys heckeFusion where
  obj := 𝟙_ (Sh Pic)
  iso := Discrete.natIso fun _ => Discrete.natIso fun _ => (λ_ (𝟙_ (ModuleCat.{0} ℚ))).symm
  iso_tensor V W := by
    refine NatTrans.ext (funext fun x => ?_)
    change (λ_ 𝐐).inv = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (λ_ 𝐐).inv ≫ (𝟙 𝐐 ▷ 𝐐 ≫ 𝐐 ◁ 𝟙 𝐐) ≫
      𝐐 ◁ (λ_ 𝐐).inv ≫ (α_ 𝐐 𝐐 𝐐).inv ≫ (𝟙 _ ≫ (λ_ 𝐐).hom) ▷ 𝐐
    monoidal

/-- Multiplication by `2` on the constant sheaf `ℚ` of `Pic(ℙ¹)`. -/
def twice : (𝟙_ (Sh Pic) : Sh Pic) ⟶ 𝟙_ (Sh Pic) :=
  Discrete.natTrans fun _ => (2 : ℚ) • 𝟙 𝐐

/-- Multiplication by `2`, a morphism of `Aut_E` from the constant eigensheaf `ℚ` of `Pic(ℙ¹)`
to itself (not the identity: `Aut_E` is `ℚ`-linear here).
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-eigenvalue-e. -/
def twiceHom : AutE.Hom constAutE constAutE where
  hom := twice
  comm _ := by
    refine NatTrans.ext (funext fun _ => ?_)
    exact leftUnitor_inv_naturality ((2 : ℚ) • 𝟙 𝐐)

/-- The unit `2` of `ℚ`. -/
abbrev twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- The constant `ℚ` on `X = ℙ¹(𝔽₂)`, the `V ↦ V^E` of `halfLocSysMonoidal`. -/
def halfLocSys : Chars ⥤ shModel.D Pts :=
  (Functor.const Chars).obj (𝟙_ (Sh Pts))

/-- `V ↦ V^E` constant `ℚ`, monoidal with unit `ε = 2` and product `μ = ½ λ` (not the
unitor structure of `trivialLocSys`). -/
instance halfLocSysMonoidal : halfLocSys.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Discrete.natIso fun _ => unitSmulIso twoUnit 𝐐
      μIso _ _ := Discrete.natIso fun _ => unitSmulIso twoUnit⁻¹ (𝐐 ⊗ 𝐐) ≪≫ λ_ 𝐐
      μIso_hom_natural_left _ _ := by
        refine NatTrans.ext (funext fun _ => ?_)
        change 𝟙 𝐐 ▷ 𝐐 ≫ ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) =
          ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ≫ 𝟙 𝐐
        simp
      μIso_hom_natural_right _ _ := by
        refine NatTrans.ext (funext fun _ => ?_)
        change 𝐐 ◁ 𝟙 𝐐 ≫ ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) =
          ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ≫ 𝟙 𝐐
        simp
      associativity _ _ _ := by
        refine NatTrans.ext (funext fun _ => ?_)
        change ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ▷ 𝐐 ≫
            ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ≫ 𝟙 𝐐 =
          (α_ 𝐐 𝐐 𝐐).hom ≫ 𝐐 ◁ ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ≫
            ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom)
        simp only [Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
          MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, smul_smul]
        congr 1
        monoidal
      left_unitality _ := by
        refine NatTrans.ext (funext fun _ => ?_)
        change (λ_ 𝐐).hom = (((twoUnit : ℚ) • 𝟙 𝐐) ▷ 𝐐) ≫
          ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ≫ 𝟙 𝐐
        simp only [Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
          MonoidalLinear.smul_whiskerRight, smul_smul, id_whiskerRight, Units.val_inv_eq_inv_val,
          Units.val_mk0]
        norm_num
      right_unitality _ := by
        refine NatTrans.ext (funext fun _ => ?_)
        change (ρ_ 𝐐).hom = (𝐐 ◁ ((twoUnit : ℚ) • 𝟙 𝐐)) ≫
          ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom) ≫ 𝟙 𝐐
        simp only [Category.id_comp, Category.comp_id, Linear.smul_comp, Linear.comp_smul,
          MonoidalLinear.whiskerLeft_smul, smul_smul, whiskerLeft_id, Units.val_inv_eq_inv_val,
          Units.val_mk0, unitors_equal]
        norm_num }

/-- A ramified eigensheaf (`X° = X`) for an eigenvalue that is not the unitor one: the constant
sheaf `ℚ` of `Pic(ℙ¹)` with `ı_n = 2 λ⁻¹`, for `V ↦ V^E` constant `ℚ` with `ε = 2`, `μ = ½ λ`
(`halfLocSys`). For the unitor structure (`trivialLocSys`, or any constant unit eigenvalue)
`ı_n = 2 λ⁻¹` is not one, as `2 ≠ 2 · 2` (`exists_const_scaledIota_iff`).
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-bun-g-y-e-ramified-y. -/
def halfRamified : RamifiedHeckeEigensheaf shModel hecke halfLocSys heckeFusion where
  obj := 𝟙_ (Sh Pic)
  iso := Discrete.natIso fun _ => Discrete.natIso fun _ =>
    unitSmulIso twoUnit _ ≪≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).symm
  iso_tensor V W := by
    refine NatTrans.ext (funext fun x => ?_)
    change ((twoUnit : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv =
      (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (((twoUnit : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫
      (𝟙 𝐐 ▷ 𝐐 ≫ 𝐐 ◁ 𝟙 𝐐) ≫ 𝐐 ◁ (((twoUnit : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv) ≫ (α_ 𝐐 𝐐 𝐐).inv ≫
      (𝟙 _ ≫ ((((twoUnit⁻¹ : ℚˣ) : ℚ) • 𝟙 (𝐐 ⊗ 𝐐)) ≫ (λ_ 𝐐).hom)) ▷ 𝐐
    simp only [Category.id_comp, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
      smul_smul, leftUnitor_inv_whisker_comp, Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num

/-- For `RamifiedHeckeEigensheaf`, `halfRamified` has `ı_n = 2 λ⁻¹` at every `n` and
every point, the value the unitor eigenvalue excludes (it forces `ı_{m+n} = ı_m ı_n`).
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-bun-g-y-e-ramified-y. -/
theorem halfRamified_iso_app (n : Chars) (x : Discrete (ULift.{1} (Pts × Pic))) :
    (halfRamified.iso.hom.app n).app x = ((2 : ℚ) • 𝟙 𝐐) ≫ (λ_ 𝐐).inv :=
  rfl

end Model

/-- `g ∈ Aut(E)` moves objects: the identity of `M` is a morphism `A ⟶ g·A` iff `g ⊠ M` is the
identity on every `V^E ⊠ M` (the `ı_V` are data, and `g` changes them).
Catalogue: rt-con-action-aut-category-aut-e. -/
theorem exists_hom_autAction_iff (g : VE ≅ VE) [NatTrans.IsMonoidal g.hom]
    (A : AutE F H VE Φ) :
    (∃ f : A ⟶ (autAction g).obj A, Hom.hom f = 𝟙 A.obj) ↔
      ∀ V, ((F.eigenKernel.map g.hom).app A.obj).app V = 𝟙 _ := by
  constructor
  · rintro ⟨f, hf⟩ V
    have h := Hom.comm f V
    rw [hf] at h
    change (H.obj V).map (𝟙 A.obj) ≫ A.iso.hom.app V ≫
        ((F.eigenKernel.map g.hom).app A.obj).app V =
      A.iso.hom.app V ≫ ((F.eigenKernel.obj VE).map (𝟙 A.obj)).app V at h
    rw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
      NatTrans.id_app] at h
    exact (cancel_epi (A.iso.hom.app V)).1 h
  · intro hg
    refine ⟨Hom.mk (𝟙 A.obj) fun V => ?_, rfl⟩
    change (H.obj V).map (𝟙 A.obj) ≫ A.iso.hom.app V ≫
        ((F.eigenKernel.map g.hom).app A.obj).app V =
      A.iso.hom.app V ≫ ((F.eigenKernel.obj VE).map (𝟙 A.obj)).app V
    rw [hg V, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]

/-- The action is a left action: `(g ≫ g')·A = g'·(g·A)` on the nose (composition of
automorphisms of `V ↦ V^E` in diagrammatic order).
Catalogue: rt-con-action-aut-category-aut-e. -/
theorem autAction_trans_obj (g g' : VE ≅ VE) [NatTrans.IsMonoidal g.hom]
    [NatTrans.IsMonoidal g'.hom] (A : AutE F H VE Φ) :
    haveI : NatTrans.IsMonoidal (g ≪≫ g').hom := NatTrans.IsMonoidal.comp g.hom g'.hom
    (autAction (g ≪≫ g')).obj A = (autAction g').obj ((autAction g).obj A) := by
  dsimp only [autAction]
  congr 1
  ext V
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, Functor.map_comp,
    Iso.app_hom, Category.assoc]

/-- An eigensheaf for `VE` transported along a monoidal isomorphism `e : VE ≅ VE'`. -/
def transport {VE' : R ⥤ F.D X} [VE'.Monoidal] (e : VE ≅ VE') [NatTrans.IsMonoidal e.hom]
    (A : AutE F H VE Φ) : AutE F H VE' Φ :=
  ⟨A.obj, A.iso ≪≫ (F.eigenKernel.mapIso e).app A.obj, fun V W => by
    have ee : ∀ V, ((F.eigenKernel.map e.hom).app A.obj).app V =
        (F.pull (fst X Bun)).map (e.hom.app V) ▷ (F.pull (snd X Bun)).obj A.obj := fun _ => rfl
    have h1 : (Φ.rel.obj W).map ((F.pull (fst X Bun)).map (e.hom.app V) ▷
          (F.pull (snd X Bun)).obj A.obj) ≫ (Φ.proj W A.obj).hom.app (VE'.obj V) =
        (Φ.proj W A.obj).hom.app (VE.obj V) ≫
          (F.pull (fst X Bun)).map (e.hom.app V) ▷ (H.obj W).obj A.obj :=
      (Φ.proj W A.obj).hom.naturality (e.hom.app V)
    have key : (F.pull (fst X Bun)).map (e.hom.app V) ▷ _ ≫
        (F.pull (fst X Bun)).obj (VE'.obj V) ◁
          (F.pull (fst X Bun)).map (e.hom.app W) ▷ (F.pull (snd X Bun)).obj A.obj ≫
        (α_ _ _ _).inv ≫ (μ (F.pull (fst X Bun)) _ _ ≫ (F.pull (fst X Bun)).map (μ VE' V W)) ▷
          (F.pull (snd X Bun)).obj A.obj =
        (α_ _ _ _).inv ≫ (μ (F.pull (fst X Bun)) _ _ ≫ (F.pull (fst X Bun)).map (μ VE V W)) ▷
          (F.pull (snd X Bun)).obj A.obj ≫
        (F.pull (fst X Bun)).map (e.hom.app (V ⊗ W)) ▷ (F.pull (snd X Bun)).obj A.obj := by
      rw [associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc]
      congr 1
      simp only [← comp_whiskerRight, Category.assoc]
      congr 1
      rw [← tensorHom_def_assoc, μ_natural_assoc, ← Functor.map_comp, ← Functor.map_comp,
        NatTrans.IsMonoidal.tensor]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.mapIso_hom, Iso.app_hom, ee]
    rw [A.iso_tensor V W]
    dsimp only [Functor.flip_obj_obj, eigenKernel, Functor.comp_obj,
      Functor.whiskeringRight_obj_obj, curriedTensor_obj_obj] at h1 key ⊢
    simp only [Category.assoc, Functor.map_comp, MonoidalCategory.whiskerLeft_comp,
      reassoc_of% h1, ← whisker_exchange_assoc, key]⟩

/-- With nothing removed (`X° = X`) and `𝟙^* ≅ 𝟭` monoidal, every eigensheaf for `E` is a ramified
eigensheaf for the eigenvalue `E := VE ⋙ 𝟙^*` on the same sheaf.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-bun-g-y-e-ramified-y. -/
theorem exists_ramified_id [NatTrans.IsMonoidal (F.pullId X).hom]
    (A : AutE F H VE Φ) :
    ∃ B : RamifiedHeckeEigensheaf F H (VE ⋙ F.pull (𝟙 X)) Φ, B.obj = A.obj :=
  haveI : NatTrans.IsMonoidal ((Functor.rightUnitor VE).symm ≪≫
      Functor.isoWhiskerLeft VE (F.pullId X).symm).hom :=
    NatTrans.IsMonoidal.comp (Functor.rightUnitor VE).inv
      (Functor.whiskerLeft VE (F.pullId X).inv)
  ⟨transport F ((Functor.rightUnitor VE).symm ≪≫ Functor.isoWhiskerLeft VE (F.pullId X).symm) A,
    rfl⟩

/-- With nothing removed (`X° = X`) and `𝟙^* ≅ 𝟭` monoidal, every ramified eigensheaf for the
eigenvalue `E := VE ⋙ 𝟙^*` is an eigensheaf for `VE`.
Catalogue: rt-con-category-aut-e-hecke-eigensheaves-bun-g-y-e-ramified-y. -/
theorem exists_unramified_of_ramified_id [NatTrans.IsMonoidal (F.pullId X).hom]
    (B : RamifiedHeckeEigensheaf F H (VE ⋙ F.pull (𝟙 X)) Φ) :
    ∃ A : AutE F H VE Φ, A.obj = B.obj :=
  haveI : NatTrans.IsMonoidal (Functor.isoWhiskerLeft VE (F.pullId X) ≪≫
      Functor.rightUnitor VE).hom :=
    NatTrans.IsMonoidal.comp (Functor.whiskerLeft VE (F.pullId X).hom)
      (Functor.rightUnitor VE).hom
  ⟨transport F (Functor.isoWhiskerLeft VE (F.pullId X) ≪≫ Functor.rightUnitor VE) B, rfl⟩

/-- The forgetful functor returns the underlying sheaf itself: `(M, ı) ↦ M`, not a shift or
another functor of `M`.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
theorem forget_obj (A : AutE F H VE Φ) :
    (AutE.forget F H VE Φ).obj A = A.obj :=
  rfl

/-- The forgetful functor `Aut_E ⥤ D(Bun)` is faithful: a morphism of `Aut_E` is its underlying
map of sheaves.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
theorem forget_faithful : (AutE.forget F H VE Φ).Faithful :=
  ⟨fun h => Hom.ext h⟩

/-- The forgetful functor `Aut_E ⥤ D(Bun)` reflects isomorphisms: the inverse of the underlying
map of a morphism of `Aut_E` again intertwines the `ı_V`.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
theorem forget_reflectsIsomorphisms :
    (AutE.forget F H VE Φ).ReflectsIsomorphisms := by
  refine ⟨fun {A B} f hf => ?_⟩
  have hf' : IsIso (Hom.hom f) := hf
  let g : B.Hom A := ⟨inv (Hom.hom f), fun V => by
    rw [← cancel_epi ((H.obj V).map (Hom.hom f)), ← CategoryTheory.Functor.map_comp_assoc,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% (Hom.comm f V), ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id]⟩
  exact ⟨g, Hom.ext (IsIso.hom_inv_id _), Hom.ext (IsIso.inv_hom_id _)⟩

variable (Dh : Type u₃) [Category.{v₃} Dh] [MonoidalCategory Dh] [MonoidalLeftAction Dh (F.D Bun)]
  [MonoidalLeftAction Dh (AutE F H VE Φ)]
  [(AutE.forget F H VE Φ).LeftLinear Dh]

/-- Unit coherence of a lift: the lineator `𝟙 ⊙ M ⟶ (𝟙 ⊙ A).obj` followed by the underlying map
of `λ : 𝟙 ⊙ A ≅ A` is the unitor `𝟙 ⊙ M ≅ M` of `D(Bun)`.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
theorem forget_μₗ_unit (A : AutE F H VE Φ) :
    μₗ (AutE.forget F H VE Φ) (𝟙_ Dh) A ≫ Hom.hom (λₗ A).hom = (λₗ A.obj).hom :=
  (μₗ_unitality (AutE.forget F H VE Φ) A).symm

/-- At the unit the inverse lineator `(𝟙 ⊙ A).obj ⟶ 𝟙 ⊙ M` is forced: it is the underlying map of
`λ : 𝟙 ⊙ A ≅ A` followed by `λ⁻¹` of `D(Bun)`.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
theorem forget_δₗ_unit (A : AutE F H VE Φ) :
    δₗ (AutE.forget F H VE Φ) (𝟙_ Dh) A = Hom.hom (λₗ A).hom ≫ (λₗ A.obj).inv := by
  show _ = (AutE.forget F H VE Φ).map (λₗ A).hom ≫
    (λₗ ((AutE.forget F H VE Φ).obj A)).inv
  rw [δₗ_unitality_inv, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Associativity coherence of a lift: the lineator at `N ⊗ N'` is determined by those at `N'`
(on `A`) and at `N` (on `N' ⊙ A`), through the associators of both actions.
Catalogue: rt-con-action-d-b-derived-category-aut-e. -/
theorem forget_μₗ_tensor (N N' : Dh) (A : AutE F H VE Φ) :
    μₗ (AutE.forget F H VE Φ) (N ⊗ N') A =
      (αₗ N N' A.obj).hom ≫ N ⊴ₗ μₗ (AutE.forget F H VE Φ) N' A ≫
      μₗ (AutE.forget F H VE Φ) N (N' ⊙ₗ A) ≫ Hom.hom (αₗ N N' A).inv := by
  show _ = (αₗ N N' ((AutE.forget F H VE Φ).obj A)).hom ≫
    N ⊴ₗ μₗ (AutE.forget F H VE Φ) N' A ≫
      μₗ (AutE.forget F H VE Φ) N (N' ⊙ₗ A) ≫
        (AutE.forget F H VE Φ).map (αₗ N N' A).inv
  rw [μₗ_associativity_inv, Iso.hom_inv_id_assoc]

end CategoryTheory.ShriekSheafFormalism.AutCategorySanity

namespace AlgebraicGeometry.AffineFlag.AutCategorySanity

open ComplementaryLemmas ComplementaryLemmas.ShriekSheafFormalism
open scoped MonObj

variable (k : Type u) [CommRing k]

open Classical in
/-- A toy sheaf formalism on the functors of `k`-algebras, `D(X) = Discrete (X(k) → ℕ)` (`⊗`
the pointwise sum), `f^*` precomposition, `f_!` the value at a chosen point of each fibre (`0` off
the image), trivial shift. Only `f^*` enters the propositions below. -/
abbrev toyModel : ShriekSheafFormalism.{u} (CommAlgCat.{u} k ⥤ Type u) where
  D X := Discrete (X.obj (.of k k) → Multiplicative ℕ)
  monoidal X := Discrete.monoidal (X.obj (.of k k) → Multiplicative ℕ)
  hasShift _ := hasShiftMk _ ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => (Functor.leftUnitor _).symm
      assoc_hom_app := fun _ _ _ _ => Subsingleton.elim _ _
      zero_add_hom_app := fun _ _ => Subsingleton.elim _ _
      add_zero_hom_app := fun _ _ => Subsingleton.elim _ _ }
  pull f := Discrete.monoidalFunctor ⟨⟨fun φ x => φ (f.app _ x), rfl⟩, fun _ _ => rfl⟩
  pushShriek f := Discrete.functor fun φ =>
    ⟨fun y => if h : ∃ x, f.app _ x = y then φ h.choose else 1⟩
  pullMonoidal _ := Discrete.monoidalFunctorMonoidal _
  pullId _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
  pullComp _ _ := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
  pushShriekId X := NatIso.ofComponents
    (fun φ => eqToIso (Discrete.ext (funext fun y => by
      have h : ∃ x, (𝟙 X : X ⟶ X).app _ x = y := ⟨y, rfl⟩
      show (if h : ∃ x, (𝟙 X : X ⟶ X).app _ x = y then φ.as h.choose else 1) = φ.as y
      rw [dif_pos h]
      exact congrArg φ.as h.choose_spec)))
    fun _ => Subsingleton.elim _ _

instance : IsCoherent (toyModel k) where
  coherentPullback := ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _⟩

variable {k}

open Classical in
/-- The skyscraper at `x` in the toy formalism. -/
def sky {X : CommAlgCat.{u} k ⥤ Type u} (x : X.obj (.of k k)) : (toyModel k).D X :=
  ⟨fun y => if y = x then Multiplicative.ofAdd 1 else 1⟩

variable (k) {H : Type u} [CommRing H] [HopfAlgebra k H] {HB : Type u} [CommRing HB]
  [HopfAlgebra k HB] (q : H →ₐc[k] HB)

/-- The action of an element of the Iwahori group on a point of the affine flag variety. -/
abbrev iwahoriSMul (R : CommAlgCat.{u} k) (i : (iwahoriGroup k q).X.obj R)
    (x : (affineFlags k q).obj R) : (affineFlags k q).obj R :=
  γ[(iwahoriGroup k q).X, affineFlags k q].app R (i, x)

/-- `I` fixes the base point `I ∈ Fl = G(K)/I`.
Catalogue: rt-con-category-p-i-y-i-y-equivariant-perverse-sheaves-d-modules-af. -/
theorem iwahoriSMul_basePoint (R : CommAlgCat.{u} k) (i : (iwahoriGroup k q).X.obj R) :
    iwahoriSMul k q R i ((convolutionFlags k q).π.app R (1 : (loopGroupPresheaf k H).obj R)) =
      (convolutionFlags k q).π.app R (1 : (loopGroupPresheaf k H).obj R) :=
  let g : (loopGroupPresheaf k H).obj R := ((EquivariantCrystal.iwahori k q).ι.app R).hom i
  (congrArg (QuotientGroup.mk (s := ((EquivariantCrystal.iwahori k q).ι.app R).hom.range))
    ((mul_one g).trans (one_mul g).symm)).trans (QuotientGroup.mk_mul_of_mem 1 ⟨i, rfl⟩)

/-- A skyscraper at a point `x` moved by some `i ∈ I` is not in `P_{I_y}`, for any heart `perv`:
it is not `I`-equivariant.
Catalogue: rt-con-category-p-i-y-i-y-equivariant-perverse-sheaves-d-modules-af. -/
theorem not_exists_iwahoriHecke_sky (perv : ObjectProperty ((toyModel k).D (affineFlags k q)))
    (i : (iwahoriGroup k q).X.obj (.of k k)) (x : (affineFlags k q).obj (.of k k))
    (hx : iwahoriSMul k q _ i x ≠ x) :
    ¬ ∃ M : IwahoriHecke k q (toyModel k) perv, M.obj.obj = sky x := by
  classical
  rintro ⟨M, hM⟩
  have h := congrFun (Discrete.eq_of_hom (M.obj.hom (fst _ _) (snd _ _)
    γ[(iwahoriGroup k q).X, affineFlags k q] (by simp [Hom.smul_def]))) (i, x)
  rw [hM] at h
  have h' : (if x = x then Multiplicative.ofAdd 1 else 1 : Multiplicative ℕ) =
      if iwahoriSMul k q _ i x = x then Multiplicative.ofAdd 1 else 1 := h
  rw [if_pos rfl, if_neg hx] at h'
  exact absurd h' (by decide)

/-- The skyscraper at the base point `1·I` lies in `P_{I_y}` exactly when it lies in the heart
`perv`: `I` fixes the base point, so it is `I`-equivariant.
Catalogue: rt-con-category-p-i-y-i-y-equivariant-perverse-sheaves-d-modules-af. -/
theorem exists_iwahoriHecke_sky_basePoint_iff
    (perv : ObjectProperty ((toyModel k).D (affineFlags k q))) :
    (∃ M : IwahoriHecke k q (toyModel k) perv, M.obj.obj =
      sky ((convolutionFlags k q).π.app _ (1 : (loopGroupPresheaf k H).obj (.of k k)))) ↔
      perv (sky ((convolutionFlags k q).π.app _ (1 : (loopGroupPresheaf k H).obj (.of k k)))) := by
  classical
  refine ⟨fun ⟨M, hM⟩ => hM ▸ M.property, fun hp => ⟨⟨
    { obj := _
      hom := fun T g x₁ x₂ h => eqToHom (Discrete.ext (funext fun t => ?_))
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
      hom_one := fun _ _ _ => ?_
      hom_comp := fun _ _ _ _ _ _ _ _ _ => ?_ }, hp⟩, rfl⟩⟩
  · subst h
    let a : (loopGroupPresheaf k H).obj (.of k k) :=
      ((EquivariantCrystal.iwahori k q).ι.app (.of k k)).hom (g.app (.of k k) t)
    have key := smul_left_cancel_iff (β := (loopGroupPresheaf k H).obj (.of k k) ⧸
      ((EquivariantCrystal.iwahori k q).ι.app (.of k k)).hom.range) a (x := x₁.app (.of k k) t)
      (y := QuotientGroup.mk 1)
    exact if_congr (key.symm.trans (Eq.congr_right
      (iwahoriSMul_basePoint k q (.of k k) (g.app (.of k k) t)))) rfl rfl
  all_goals exact Subsingleton.elim (α := ((_ : Discrete _) ⟶ _)) _ _

/-- The convolution pushes the twisted product forward along `[g, x] ↦ g·x`.
Catalogue: rt-con-category-p-i-y-i-y-equivariant-perverse-sheaves-d-modules-af. -/
theorem convolutionFlags_q_snd :
    (convolutionFlags k q).q ≫ snd _ _ = γ[(loopGroup k H).X, affineFlags k q] :=
  lift_snd _ _

end AlgebraicGeometry.AffineFlag.AutCategorySanity
