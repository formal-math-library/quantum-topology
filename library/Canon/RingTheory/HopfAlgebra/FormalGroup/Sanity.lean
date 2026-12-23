import Canon.Lemmas.ComplementaryLemmas.Dieudonne.AdditiveGroup
import Canon.RingTheory.HopfAlgebra.Dieudonne.Connected.Sanity
import Canon.RingTheory.HopfAlgebra.FormalGroup
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.LocalProperties.Reduced

open CategoryTheory Limits Coalgebra TensorProduct

universe u

namespace CommFormalGroup

variable (κ : Type u) [Field κ]

/-- The zero algebra as an object of `CAlg^fd_κ`. -/
abbrev zeroAlg : FDCommAlgCat.{u} κ := ⟨CommAlgCat.of κ PUnit.{u + 1}, inferInstance⟩

/-- `κ` as an object of `CAlg^fd_κ`. -/
abbrev unitAlg : FDCommAlgCat.{u} κ := ⟨CommAlgCat.of κ κ, Module.Finite.self κ⟩

/-- The zero algebra is terminal in `CAlg^fd_κ`. -/
def zeroAlgIsTerminal : IsTerminal (zeroAlg κ) :=
  IsTerminal.ofUniqueHom
    (fun R => ObjectProperty.homMk (CommAlgCat.ofHom
      { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }))
    (fun R f => by
      apply ObjectProperty.hom_ext
      apply CommAlgCat.hom_ext
      exact AlgHom.ext fun _ => Subsingleton.elim _ _)

/-- A commutative formal group sends the zero algebra (terminal in `CAlg^fd_κ`) to the trivial
group.
Catalogue: ht-def-formal-group-3. -/
theorem subsingleton_obj_zeroAlg (G : CommFormalGroup κ) :
    Subsingleton (G.obj.obj (zeroAlg κ)) := by
  have := G.property
  exact AddCommGrpCat.isZero_iff_subsingleton.mp
    ((zeroAlgIsTerminal κ).isTerminalObj G.obj).isZero

/-- The constant functor at `ℤ` does not preserve finite limits, so it is not a formal group.
Catalogue: ht-def-formal-group-3. -/
theorem not_preservesFiniteLimits_const_int :
    ¬ PreservesFiniteLimits
      ((Functor.const (FDCommAlgCat.{u} κ)).obj (AddCommGrpCat.of (ULift.{u} ℤ))) := by
  intro h
  have hs := subsingleton_obj_zeroAlg κ ⟨_, h⟩
  have h01 : (0 : ULift.{u} ℤ) = 1 := @Subsingleton.elim (ULift.{u} ℤ) hs 0 1
  exact absurd (congrArg ULift.down h01) (by simp)

/-- The subgroup `1 + Nil(R)` of the units of a commutative ring `R`. -/
def unitsOneAddNil (R : Type u) [CommRing R] : Subgroup Rˣ where
  carrier := {v | (v : R) - 1 ∈ nilradical R}
  one_mem' := by simp
  mul_mem' {v w} hv hw := by
    have : ((v * w : Rˣ) : R) - 1 = v * ((w : R) - 1) + ((v : R) - 1) := by push_cast; ring
    change _ ∈ nilradical R
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) hv
  inv_mem' {v} hv := by
    have : ((v⁻¹ : Rˣ) : R) - 1 = -(((v⁻¹ : Rˣ) : R) * ((v : R) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one, neg_sub]
    change _ ∈ nilradical R
    rw [this]
    exact (nilradical R).neg_mem (Ideal.mul_mem_left _ _ hv)

/-- The formal multiplicative group `Ĝ_m : CAlg^fd_κ → Ab`, `R ↦ 1 + Nil(R) ⊆ Rˣ`. -/
def formalMultiplicative : FDCommAlgCat.{u} κ ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (Additive (unitsOneAddNil R.obj))
  map {R S} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (((Units.map (f.hom.hom : R.obj →* S.obj)).comp (unitsOneAddNil R.obj).subtype).codRestrict
      (unitsOneAddNil S.obj) fun v => by
        have h := (mem_nilradical.mp v.2).map f.hom.hom
        rw [map_sub, map_one] at h
        exact mem_nilradical.mpr h))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Test (the terminal-object part): `Ĝ_m` preserves the terminal object of `CAlg^fd_κ`, since
`1 + Nil(0)` is trivial.
Catalogue: ht-def-formal-group-3. -/
theorem preservesLimit_empty_formalMultiplicative :
    PreservesLimit (Functor.empty.{0} (FDCommAlgCat.{u} κ)) (formalMultiplicative κ) := by
  refine preservesLimit_of_preserves_limit_cone (zeroAlgIsTerminal κ)
    ((isLimitMapConeEmptyConeEquiv _ _).symm ?_)
  have : Subsingleton ((formalMultiplicative κ).obj (zeroAlg κ)) :=
    ⟨fun x y => Additive.toMul.injective (Subtype.ext (Units.ext (Subsingleton.elim _ _)))⟩
  exact (AddCommGrpCat.isZero_of_subsingleton _).isTerminal

variable {κ} {G G' G'' G₃ G₄ : CommFormalGroup κ}

/-- A bilinear map vanishes when its first argument is zero.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
theorem BilinearMap.app_zero_left (b : BilinearMap G G' G'') (R : FDCommAlgCat κ)
    (y : G'.obj.obj R) : b.app R 0 y = 0 := by
  simp

/-- Pulling a value of a bilinear map back along `f` then `g` is computed on the arguments.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
theorem BilinearMap.naturality_two (b : BilinearMap G G' G'') {R S T : FDCommAlgCat κ}
    (f : R ⟶ S) (g : S ⟶ T) (x : G.obj.obj R) (y : G'.obj.obj R) :
    (G''.obj.map g).hom ((G''.obj.map f).hom (b.app R x y)) =
      b.app T ((G.obj.map g).hom ((G.obj.map f).hom x))
        ((G'.obj.map g).hom ((G'.obj.map f).hom y)) := by
  rw [b.naturality f, b.naturality g]

/-- Composing a bilinear map with two homomorphisms in turn is composing with their composite.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
theorem BilinearMap.comp_comp (b : BilinearMap G G' G'') (φ : G'' ⟶ G₃) (ψ : G₃ ⟶ G₄) :
    (b.comp φ).comp ψ = b.comp (φ ≫ ψ) := by
  obtain ⟨app, nat⟩ := b
  simp only [BilinearMap.comp, BilinearMap.mk.injEq]
  funext R
  ext x y
  rfl

/-- Composing a bilinear map with the identity does nothing.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
theorem BilinearMap.comp_id (b : BilinearMap G G' G'') : b.comp (𝟙 G'') = b := by
  obtain ⟨app, nat⟩ := b
  simp only [BilinearMap.comp, BilinearMap.mk.injEq]
  funext R
  ext x y
  rfl

/-- Bilinear maps `G × G' → G''` are the natural transformations `G × G' → G''` of `Type`-valued
functors on `CAlg^fd_κ` which are additive in each variable.
Catalogue: ht-def-bilinear-map-of-formal-groups. -/
theorem BilinearMap.nonempty_equiv_natTrans :
    Nonempty (BilinearMap G G' G'' ≃
      {η : FunctorToTypes.prod (G.obj ⋙ forget _) (G'.obj ⋙ forget _) ⟶ G''.obj ⋙ forget _ //
        (∀ R (x x' : G.obj.obj R) (y : G'.obj.obj R),
          η.app R (x + x', y) = η.app R (x, y) + η.app R (x', y)) ∧
        ∀ R (x : G.obj.obj R) (y y' : G'.obj.obj R),
          η.app R (x, y + y') = η.app R (x, y) + η.app R (x, y')}) :=
  ⟨{ toFun := fun b => ⟨{ app := fun R => TypeCat.ofHom fun p => b.app R p.1 p.2
                          naturality := fun R S f => by
                            ext p
                            exact (b.naturality f p.1 p.2).symm },
        fun R x x' y => DFunLike.congr_fun (map_add (b.app R) x x') y,
        fun R x y y' => map_add (b.app R x) y y'⟩
     invFun := fun η =>
       { app := fun R => AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => η.1.app R (x, y))
            (η.2.2 R x)) fun x x' => AddMonoidHom.ext (η.2.1 R x x')
         naturality := fun {R S} f x y =>
          (ConcreteCategory.congr_hom (η.1.naturality f)
            ((x, y) : G.obj.obj R × G'.obj.obj R)).symm }
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Homomorphisms out of a tensor product agreeing after composition with `λ_u` are equal.
Catalogue: ht-con-tensor-product-of-formal-groups. -/
theorem TensorProduct.hom_ext (T : TensorProduct G G') {φ ψ : T.obj ⟶ G''}
    (h : T.bilin.comp φ = T.bilin.comp ψ) : φ = ψ :=
  (T.universal G'').1 h

/-- Any two tensor products of `G` and `G'` are isomorphic formal groups.
Catalogue: ht-con-tensor-product-of-formal-groups. -/
theorem TensorProduct.nonempty_iso (T T' : TensorProduct G G') : Nonempty (T.obj ≅ T'.obj) := by
  obtain ⟨φ, hφ⟩ := (T.universal T'.obj).2 T'.bilin
  obtain ⟨ψ, hψ⟩ := (T'.universal T.obj).2 T.bilin
  dsimp only at hφ hψ
  refine ⟨⟨φ, ψ, T.hom_ext ?_, T'.hom_ext ?_⟩⟩
  · rw [← BilinearMap.comp_comp, hφ, hψ, BilinearMap.comp_id]
  · rw [← BilinearMap.comp_comp, hψ, hφ, BilinearMap.comp_id]

/-- If `G` is the trivial formal group, every tensor product `G ⊗ G'` is initial: bilinear maps out
of `G × G'` are all zero.
Catalogue: ht-con-tensor-product-of-formal-groups. -/
theorem TensorProduct.nonempty_isInitial_of_subsingleton (T : TensorProduct G G')
    (hG : ∀ R, Subsingleton (G.obj.obj R)) : Nonempty (IsInitial T.obj) := by
  have hb : ∀ (Y : CommFormalGroup κ) (b b' : BilinearMap G G' Y), b = b' := by
    intro Y ⟨app, nat⟩ ⟨app', nat'⟩
    have : app = app' := funext fun R => AddMonoidHom.ext fun x => by
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    subst this
    rfl
  have z : ∀ Y : CommFormalGroup κ, BilinearMap G G' Y := fun Y =>
    ⟨fun _ => 0, fun f x y => by simp only [AddMonoidHom.zero_apply, map_zero]⟩
  exact ⟨IsInitial.ofUniqueHom (fun Y => ((T.universal Y).2 (z Y)).choose)
    fun Y φ => (T.universal Y).1 (hb Y _ _)⟩

end CommFormalGroup

namespace HopfAlgebra

variable (κ : Type u) [Field κ]

/-- `Spf H^∨` is trivial on the zero algebra: `0 ⊗_κ H = 0` has only the grouplike `1`.
Catalogue: ht-con-formal-group-associated-to-a-hopf-algebra. -/
theorem subsingleton_formalGroup_obj_zeroAlg (H : Type u) [CommRing H] [HopfAlgebra κ H] :
    Subsingleton ((formalGroup κ H).obj (CommFormalGroup.zeroAlg κ)) := by
  have hz : Subsingleton (PUnit.{u + 1} ⊗[κ] H) := by
    refine subsingleton_of_zero_eq_one ?_
    rw [Algebra.TensorProduct.one_def, show (1 : PUnit.{u + 1}) = 0 from rfl, zero_tmul]
  exact ⟨fun x y =>
    Additive.toMul.injective (GroupLike.val_injective (@Subsingleton.elim _ hz _ _))⟩

/-- For the group algebra `κ[ℤ]`, `Spf κ[ℤ]^∨(κ) = GLike(κ[ℤ]) ≅ ℤ` is nontrivial: the grouplike
`1 ⊗ t` is not `1`.
Catalogue: ht-con-formal-group-associated-to-a-hopf-algebra. -/
theorem nontrivial_formalGroup_laurent_obj_unitAlg :
    Nontrivial ((formalGroup κ (AddMonoidAlgebra κ ℤ)).obj (CommFormalGroup.unitAlg κ)) := by
  have hg : IsGroupLikeElem κ ((1 : κ) ⊗ₜ[κ] AddMonoidAlgebra.single (1 : ℤ) (1 : κ)) := by
    rw [← isGroupLikeElem_map_equiv (Bialgebra.TensorProduct.lid κ (AddMonoidAlgebra κ ℤ)),
      Bialgebra.TensorProduct.lid_tmul, one_smul]
    exact AddMonoidAlgebra.isGroupLikeElem_single_one 1
  refine ⟨⟨Additive.ofMul ⟨_, hg⟩, 0, fun h => ?_⟩⟩
  have h1 : (1 : κ) ⊗ₜ[κ] AddMonoidAlgebra.single (1 : ℤ) (1 : κ) = 1 :=
    congrArg (fun z => (Additive.toMul z).1) h
  have h2 := congrArg (Bialgebra.TensorProduct.lid κ (AddMonoidAlgebra κ ℤ)) h1
  rw [Bialgebra.TensorProduct.lid_tmul, one_smul, map_one, AddMonoidAlgebra.one_def] at h2
  exact one_ne_zero (AddMonoidAlgebra.single_left_injective one_ne_zero h2)

end HopfAlgebra

namespace AlgebraicGeometry

variable (A : Type u) [CommRing A]

/-- The formal additive group `Ĝ_a = Spf A[[x]]`, `B ↦ Nil(B)` under addition. -/
def formalAdditive : CommAlgCat.{u} A ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (nilradical B)
  map f := AddCommGrpCat.ofHom
    { toFun := fun x => ⟨f.hom x.1, mem_nilradical.mpr ((mem_nilradical.mp x.2).map f.hom)⟩
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' := fun x y => Subtype.ext (map_add f.hom x.1 y.1) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The formal additive group `Spf A[[x]]` with `x₁ + x₂` is a formal group over `Spec A`.
Catalogue: ht-def-formal-group-2. -/
theorem exists_formalGroupOverSpec_formalAdditive :
    ∃ G : FormalGroupOverSpec A, G.toFunctor = formalAdditive A := by
  refine ⟨{ toFunctor := formalAdditive A
            subsingleton := fun B _ => ⟨fun x y => Subtype.ext (Subsingleton.elim (α := B) _ _)⟩
            locally_formal_line := ⟨{1}, by simp, fun B => ?_, fun a _ =>
              ⟨fun B _ => Equiv.refl _, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩⟩ }, rfl⟩
  let L := Localization.Away (algebraMap A B 1)
  let e : B ≃ₐ[B] L := IsLocalization.atUnits B (Submonoid.powers (algebraMap A B 1)) (S := L)
    (by rw [map_one, Submonoid.powers_one]; exact bot_le)
  have he : ∀ b : B, (toAwayAlg B 1).hom b = e b := fun b => by
    change algebraMap B L b = Algebra.ofId B L b
    rfl
  refine ⟨fun x y h => Subtype.ext (e.injective ?_), fun z _ => ?_⟩
  · rw [← he, ← he]
    exact congrArg Subtype.val (h 1 (Finset.mem_singleton_self 1))
  · have hz := (z 1 (Finset.mem_singleton_self 1)).2
    refine ⟨⟨e.symm (z 1 (Finset.mem_singleton_self 1)).1, ?_⟩, fun a ha => ?_⟩
    · exact mem_nilradical.mpr ((IsNilpotent.map_iff e.symm.injective).mpr (mem_nilradical.mp hz))
    · obtain rfl := Finset.mem_singleton.mp ha
      exact Subtype.ext ((he _).trans (e.apply_symm_apply _))

/-- Base change preserves the formal additive group: for `f : A → A'`, `f*Ĝ_a` is a formal group
over `Spec A'` (it is `Ĝ_a` over `A'`).
Catalogue: ht-def-formal-group-2. -/
theorem exists_formalGroupOverSpec_baseChange_formalAdditive {A' : Type u} [CommRing A']
    (f : A →+* A') (G : FormalGroupOverSpec A) (hG : G.toFunctor = formalAdditive A) :
    ∃ G' : FormalGroupOverSpec A', G'.toFunctor = G.baseChange f := by
  obtain ⟨G', hG'⟩ := exists_formalGroupOverSpec_formalAdditive A'
  exact ⟨G', by rw [hG', FormalGroupOverSpec.baseChange, hG]; rfl⟩

/-- Over `κ × κ` every formal group is trivial on `κ × κ`: by the gluing condition `G(κ × κ)`
embeds in the values on the `(κ × κ)[1/a]`, where `G ≅ Nil = 0` as `κ × κ` is reduced. This
excludes presheaves such as `B ↦ Nil(B) × (e₁B ⊗_ℤ e₂B)` which are locally `Nil` but not sheaves.
Catalogue: ht-def-formal-group-2. -/
theorem subsingleton_formalGroupOverSpec_obj_prod (κ : Type u) [Field κ]
    (G : FormalGroupOverSpec (κ × κ)) :
    Subsingleton (G.toFunctor.obj (CommAlgCat.of (κ × κ) (κ × κ))) := by
  obtain ⟨s, -, hsheaf, hloc⟩ := G.locally_formal_line
  let B := CommAlgCat.of (κ × κ) (κ × κ)
  refine ⟨fun x y => (hsheaf B).1 x y fun a ha => ?_⟩
  obtain ⟨e, -, -⟩ := hloc a ha
  have : IsReduced B := (inferInstance : IsReduced (κ × κ))
  let L := Localization.Away (algebraMap (κ × κ) B a)
  have hu : IsUnit (algebraMap (κ × κ) (awayAlg B a) a) := by
    change IsUnit (algebraMap (κ × κ) L a)
    rw [IsScalarTower.algebraMap_apply (κ × κ) B L]
    exact IsLocalization.Away.algebraMap_isUnit (algebraMap (κ × κ) B a)
  have : Subsingleton (nilradical (awayAlg B a)) := by
    change Subsingleton (nilradical L)
    refine ⟨fun u v => Subtype.ext ?_⟩
    rw [(nilradical_eq_zero L).le u.2, (nilradical_eq_zero L).le v.2]
  exact (e _ hu).injective (Subsingleton.elim _ _)

/-- Over a field no functor with only trivial values is a formal group: it would have to be
`Nil(B)` on the dual numbers `B = κ[ε]`, which contain `ε ≠ 0`.
Catalogue: ht-def-formal-group-2. -/
theorem not_exists_formalGroupOverSpec_subsingleton (κ : Type u) [Field κ] :
    ¬ ∃ G : FormalGroupOverSpec κ, ∀ B, Subsingleton (G.toFunctor.obj B) := by
  rintro ⟨G, hG⟩
  obtain ⟨s, hs, -, h⟩ := G.locally_formal_line
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ s, a ≠ 0 := by
    by_contra! hall
    have hle : Ideal.span (s : Set κ) ≤ ⊥ :=
      Ideal.span_le.mpr fun a ha' => by simp [hall a ha']
    rw [hs] at hle
    exact top_ne_bot (le_bot_iff.mp hle)
  obtain ⟨e, -, -⟩ := h a ha
  let B : CommAlgCat.{u} κ := CommAlgCat.of κ (DualNumber κ)
  have hB : IsUnit (algebraMap κ B a) := (IsUnit.mk0 a ha0).map _
  have hε : (DualNumber.eps : DualNumber κ) ∈ nilradical (DualNumber κ) :=
    mem_nilradical.mpr ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  have := hG B
  have h0 := (e B hB).symm.injective
    (Subsingleton.elim ((e B hB).symm ⟨DualNumber.eps, hε⟩) ((e B hB).symm 0))
  have h1 := congrArg (fun z => TrivSqZeroExt.snd (z.1 : DualNumber κ)) h0
  simp at h1

end AlgebraicGeometry

namespace ComplementaryLemmas.Dieudonne

open CommCocommBialgCat DieudonneFunctor

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p]

variable (p) in
/-- The canonical map `Prim(H) → DM(H)`. -/
noncomputable def ofPrimitives (H : ConnectedHopfCat.{u, u} κ) :
    Bialgebra.primitives κ H.obj.obj.obj →+ module p H :=
  primitivesHom p κ H.obj.obj.obj

/-- `Prim(H)` is the kernel of `V` on `DM(H)`.
Catalogue: ht-def-dieudonn-module-2. -/
theorem V_smul_eq_zero_iff (H : ConnectedHopfCat.{u, u} κ) (x : module p H) :
    DieudonneRing.V p κ • x = 0 ↔ ∃! h, ofPrimitives p H h = x := by
  rw [show DieudonneRing.V p κ • x = HopfAlgebra.DieudonneModule.verschiebung p κ _ x from
    V_smul _]
  constructor
  · intro hx
    obtain ⟨h, rfl⟩ := exists_primitivesHom_eq hx
    exact ⟨h, rfl, fun h' hh => primitivesHom_injective hh⟩
  · rintro ⟨h, rfl, -⟩
    exact verschiebung_primitivesHom h

/-- `W(κ)` acts on `Prim(H) ⊆ DM(H)` through the `κ`-vector space `Prim(H)`, not through another
automorphism of `κ`.
Catalogue: ht-def-dieudonn-module-2. -/
theorem ι_smul_ofPrimitives (H : ConnectedHopfCat.{u, u} κ) (a : WittVector p κ)
    (h : Bialgebra.primitives κ H.obj.obj.obj) :
    DieudonneRing.ι a • ofPrimitives p H h = ofPrimitives p H (a.coeff 0 • h) :=
  (ι_smul a _).trans (smul_primitivesHom a h)

/-- The map `Prim(H) → DM(H)` is inverse to the inclusion `ρ : DM(H) → H` of sets.
Catalogue: ht-def-dieudonn-module-2. -/
theorem rho_ofPrimitives (H : ConnectedHopfCat.{u, u} κ)
    (h : Bialgebra.primitives κ H.obj.obj.obj) :
    HopfAlgebra.DieudonneModule.rho p κ _ (ofPrimitives p H h) = h :=
  (DieudonneConnectedSanity.module_rho_of 0 _).trans (levelHom_ofPrimitive h 0)

/-- `DM(φ)` is `φ` on the primitive elements.
Catalogue: ht-def-dieudonn-module-2. -/
theorem map_ofPrimitives {H H' : ConnectedHopfCat.{u, u} κ} (f : H ⟶ H')
    (h : Bialgebra.primitives κ H.obj.obj.obj) (h' : Bialgebra.primitives κ H'.obj.obj.obj)
    (hf : (h' : H'.obj.obj.obj) = f.hom.hom.hom (h : H.obj.obj.obj)) :
    ((DieudonneFunctor p κ).map f).hom (ofPrimitives p H h) = ofPrimitives p H' h' :=
  map_primitivesHom _ h h' hf.symm

/-- `V` is locally nilpotent on `DM(H)`.
Catalogue: ht-def-dieudonn-module-2. -/
theorem isVNilpotent_module (H : ConnectedHopfCat.{u, u} κ) :
    DieudonneRing.IsVNilpotent p κ (module p H) :=
  isVNilpotent

end ComplementaryLemmas.Dieudonne

namespace DieudonneFunctor

open ComplementaryLemmas.Dieudonne

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] [PerfectRing κ p]

/-- A connected Hopf algebra without nonzero primitives has zero Dieudonné module (`V` is locally
nilpotent on `DM(H)` and injective, as its kernel is `Prim(H) = 0`).
Catalogue: ht-def-dieudonn-module-2. -/
theorem subsingleton_module_of_primitives_eq_bot (H : CommCocommBialgCat.ConnectedHopfCat.{u, u} κ)
    (h : Bialgebra.primitives κ H.obj.obj.obj = ⊥) : Subsingleton (module p H) := by
  have hV (x : module p H) (hx : DieudonneRing.V p κ • x = 0) : x = 0 := by
    obtain ⟨y, rfl, -⟩ := (V_smul_eq_zero_iff H x).1 hx
    rw [show y = 0 from Subtype.ext ((Submodule.eq_bot_iff _).1 h _ y.2), map_zero]
  have key (n : ℕ) (x : module p H) (hx : DieudonneRing.V p κ ^ n • x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih => exact hV x (ih _ (by rwa [pow_succ, mul_smul] at hx))
  refine ⟨fun x y => ?_⟩
  obtain ⟨n, hn⟩ := isVNilpotent_module H (x - y)
  exact sub_eq_zero.1 (key n _ hn)

/-- A connected Hopf algebra with a nonzero primitive has a nonzero Dieudonné module.
Catalogue: ht-def-dieudonn-module-2. -/
theorem nontrivial_module_of_primitives_ne_bot (H : CommCocommBialgCat.ConnectedHopfCat.{u, u} κ)
    (h : Bialgebra.primitives κ H.obj.obj.obj ≠ ⊥) : Nontrivial (module p H) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨⟨ofPrimitives p H ⟨x, hx⟩, 0, fun h0 => hx0 <| congrArg Subtype.val <|
    primitivesHom_injective (h0.trans (map_zero _).symm)⟩⟩

/-- If `f : H → H'` sends a primitive `x` to a nonzero primitive `y`, then `DM(f) ≠ 0`.
Catalogue: ht-def-dieudonn-module-2. -/
theorem map_ne_zero_of_primitive {H H' : CommCocommBialgCat.ConnectedHopfCat.{u, u} κ} (f : H ⟶ H')
    (x : Bialgebra.primitives κ H.obj.obj.obj) (y : Bialgebra.primitives κ H'.obj.obj.obj)
    (hxy : (y : H'.obj.obj.obj) = f.hom.hom.hom (x : H.obj.obj.obj)) (hy : y ≠ 0) :
    (DieudonneFunctor p κ).map f ≠ 0 := by
  intro h0
  have h := map_ofPrimitives (p := p) f x y hxy
  rw [h0, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact hy (primitivesHom_injective (h.symm.trans (map_zero _).symm))

/-- The Dieudonné module of the additive group is not zero.
Catalogue: ht-def-dieudonn-module-2. -/
theorem nontrivial_module_additiveHopf : Nontrivial (module p (additiveHopf κ)) :=
  nontrivial_module_of_primitives_ne_bot _ fun h =>
    additiveX_ne_zero κ (Subtype.ext ((Submodule.eq_bot_iff _).1 h _ (additiveX κ).2))

end DieudonneFunctor
