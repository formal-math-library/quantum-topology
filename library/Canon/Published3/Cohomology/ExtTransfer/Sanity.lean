import Canon.Published3.Cohomology.ExtTransfer
import Canon.Published3.Representation.RelativeTrace.Sanity
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
import Mathlib.RepresentationTheory.Coinduced

/-!
# Tests for the transfer between Ext groups

The transfer is compatible with the composition with classes that are defined over the larger
object, and this together with its values in degree zero determines it. For a subgroup of finite
index it is the sum of the conjugates in degree zero, and the transfer of a restricted class is the
class multiplied by the index. The restriction of modules to a subalgebra over which restriction
preserves projective modules has an exact right adjoint, so that every relative trace gives a
transfer.
-/

namespace Published3.ExtTransfer

open CategoryTheory Abelian Limits

universe w w' v v' u u'

section Induction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C]

/-- Every class is obtained from morphisms by composition with classes of short exact sequences. -/
theorem ext_induction {P : ∀ {X Y : C} {n : ℕ}, Ext.{w} X Y n → Prop}
    (mk₀ : ∀ {X Y : C} (f : X ⟶ Y), P (.mk₀ f))
    (extClass_comp : ∀ {S : ShortComplex C} (hS : S.ShortExact) {Y : C} {n : ℕ}
      (a : Ext.{w} S.X₁ Y n), P a → P (hS.extClass.comp a (add_comm 1 n)))
    {X Y : C} {n : ℕ} (a : Ext.{w} X Y n) : P a := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 a
    exact mk₀ f
  | succ n ih =>
    have hS : (ShortComplex.mk (kernel.ι (Projective.π X)) (Projective.π X)
        (kernel.condition _)).ShortExact := { exact := ShortComplex.exact_kernel _ }
    obtain ⟨b, rfl⟩ := Ext.contravariant_sequence_exact₃ hS _ a (Ext.eq_zero_of_projective _)
      (add_comm 1 n)
    exact extClass_comp hS b (ih b)

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] {F : C ⥤ D} {G : D ⥤ C}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

omit [EnoughProjectives C] in
private theorem map_map_extClass {S : ShortComplex C} (hS : S.ShortExact) :
    (hS.extClass.mapExactFunctor F).mapExactFunctor G =
      ((hS.map_of_exact F).map_of_exact G).extClass :=
  (congrArg _ (Ext.mapExactFunctor_extClass F hS)).trans (Ext.mapExactFunctor_extClass G _)

/-- A natural map `G F N → N` commutes with classes. -/
theorem map_map_comp_app (τ : F ⋙ G ⟶ 𝟭 C) {M N : C} {n : ℕ} (b : Ext.{w} M N n) :
    ((b.mapExactFunctor F).mapExactFunctor G).comp (.mk₀ (τ.app N)) (add_zero n) =
      (Ext.mk₀ (τ.app M)).comp b (zero_add n) := by
  induction b using ext_induction with
  | mk₀ f =>
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg _ (τ.naturality f)
  | @extClass_comp S hS Y n a ih =>
    have h : ((hS.extClass.mapExactFunctor F).mapExactFunctor G).comp (.mk₀ (τ.app S.X₁))
        (add_zero 1) = (Ext.mk₀ (τ.app S.X₃)).comp hS.extClass (zero_add 1) :=
      (congrArg (fun z => Ext.comp z _ _) (map_map_extClass hS)).trans
        (((hS.map_of_exact F).map_of_exact G).extClass_naturality hS (S.mapNatTrans τ))
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, ih,
      ← Ext.comp_assoc_of_second_deg_zero, h]
    exact Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 n) (by omega)

/-- A natural map `M → G F M` commutes with classes. -/
theorem app_comp_map_map (η : 𝟭 C ⟶ F ⋙ G) {M N : C} {n : ℕ} (b : Ext.{w} M N n) :
    (Ext.mk₀ (η.app M)).comp ((b.mapExactFunctor F).mapExactFunctor G) (zero_add n) =
      b.comp (.mk₀ (η.app N)) (add_zero n) := by
  induction b using ext_induction with
  | mk₀ f =>
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    exact congrArg _ (η.naturality f).symm
  | @extClass_comp S hS Y n a ih =>
    have h : (Ext.mk₀ (η.app S.X₃)).comp ((hS.extClass.mapExactFunctor F).mapExactFunctor G)
        (zero_add 1) = hS.extClass.comp (.mk₀ (η.app S.X₁)) (add_zero 1) :=
      (congrArg (fun z => Ext.comp _ z _) (map_map_extClass hS)).trans
        (hS.extClass_naturality ((hS.map_of_exact F).map_of_exact G) (S.mapNatTrans η)).symm
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.comp_assoc_of_third_deg_zero, ← ih,
      ← Ext.comp_assoc_of_second_deg_zero, ← h]
    exact (Ext.comp_assoc _ _ _ (zero_add 1) (add_comm 1 n) (by omega)).symm

end Induction

section Transfer

variable {k : Type*} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [G.Additive] [G.Linear k] [PreservesFiniteColimits G]
  (adj : F ⊣ G) (τ : F ⋙ G ⟶ 𝟭 C)

theorem extTransfer_apply [PreservesFiniteLimits G] {M N : C} {n : ℕ}
    (x : Ext.{w'} (F.obj M) (F.obj N) n) :
    extTransfer.{w} k adj τ M N n x =
      ((Ext.mk₀ (adj.unit.app M)).comp (x.mapExactFunctor G) (zero_add n)).comp
        (Ext.mk₀ (τ.app N)) (add_zero n) :=
  rfl

/-- In degree zero the transfer of a morphism `f : F M → F N` is `M → G F M → G F N → N`. -/
theorem extTransfer_mk₀ {M N : C} (f : F.obj M ⟶ F.obj N) :
    extTransfer.{w, w'} k adj τ M N 0 (.mk₀ f) = .mk₀ (adj.unit.app M ≫ G.map f ≫ τ.app N) := by
  have := adj.rightAdjoint_preservesLimits
  rw [extTransfer_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Category.assoc]

/-- A relative trace, that is a family of maps `Hom(F M, F N) → Hom(M, N)` compatible with the
composition with morphisms `a` and `b` on both sides, extends to a transfer in all degrees. -/
theorem exists_extTransfer_mk₀_eq (tr : ∀ {M N : C}, (F.obj M ⟶ F.obj N) → (M ⟶ N))
    (map_comp : ∀ {L M N : C} (a : L ⟶ M) (f : F.obj M ⟶ F.obj N), tr (F.map a ≫ f) = a ≫ tr f)
    (comp_map : ∀ {L M N : C} (f : F.obj L ⟶ F.obj M) (b : M ⟶ N), tr (f ≫ F.map b) = tr f ≫ b) :
    ∃ τ : F ⋙ G ⟶ 𝟭 C, ∀ {M N : C} (f : F.obj M ⟶ F.obj N),
      extTransfer.{w, w'} k adj τ M N 0 (.mk₀ f) = .mk₀ (tr f) := by
  refine ⟨{ app N := tr (adj.counit.app (F.obj N)), naturality := fun M N b => ?_ }, fun f => ?_⟩
  · exact (map_comp _ _).symm.trans
      ((congrArg tr (adj.counit_naturality (F.map b))).trans (comp_map _ b))
  · rw [extTransfer_mk₀]
    refine congrArg _ ?_
    rw [← map_comp, ← map_comp]
    exact congrArg tr (by simp)

variable [EnoughProjectives C] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The transfer commutes with the composition with classes over the larger object. -/
theorem extTransfer_comp {L M N : C} {m n p : ℕ} (x : Ext.{w'} (F.obj L) (F.obj M) m)
    (b : Ext.{w} M N n) (h : m + n = p) :
    extTransfer k adj τ L N p (x.comp (b.mapExactFunctor F) h) =
      (extTransfer k adj τ L M m x).comp b h := by
  have := adj.rightAdjoint_preservesLimits
  rw [extTransfer_apply, extTransfer_apply, Ext.mapExactFunctor_comp,
    Ext.comp_assoc_of_second_deg_zero, ← map_map_comp_app, ← Ext.comp_assoc_of_third_deg_zero]
  exact congrArg (fun z => Ext.comp z _ _)
    (Ext.comp_assoc _ _ _ (zero_add m) h (by omega)).symm

theorem comp_extTransfer {L M N : C} {m n p : ℕ} (a : Ext.{w} L M m)
    (x : Ext.{w'} (F.obj M) (F.obj N) n) (h : m + n = p) :
    extTransfer k adj τ L N p ((a.mapExactFunctor F).comp x h) =
      a.comp (extTransfer k adj τ M N n x) h := by
  have := adj.rightAdjoint_preservesLimits
  rw [extTransfer_apply, extTransfer_apply, Ext.mapExactFunctor_comp,
    ← Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_second_deg_zero,
    ← app_comp_map_map adj.unit]
  exact congrArg (fun z => Ext.comp z _ _)
    (Ext.comp_assoc _ _ _ (zero_add m) h (by omega)).symm

/-- The transfer of a restricted class is the class composed with the trace of the identity. -/
theorem extTransfer_mapExactFunctor {M N : C} {n : ℕ} (a : Ext.{w} M N n) :
    extTransfer.{w, w'} k adj τ M N n (a.mapExactFunctor F) =
      (Ext.mk₀ (adj.unit.app M ≫ τ.app M)).comp a (zero_add n) := by
  have := adj.rightAdjoint_preservesLimits
  rw [extTransfer_apply, Ext.comp_assoc_of_third_deg_zero, map_map_comp_app,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- When `F` preserves projective objects, the transfer is the only family of maps with its values
in degree zero which commutes with the composition with classes of short exact sequences. -/
theorem eq_extTransfer [F.PreservesProjectiveObjects]
    (t : ∀ {M N : C} {n : ℕ}, Ext.{w'} (F.obj M) (F.obj N) n → Ext.{w} M N n)
    (mk₀ : ∀ {M N : C} (f : F.obj M ⟶ F.obj N),
      t (.mk₀ f) = .mk₀ (adj.unit.app M ≫ G.map f ≫ τ.app N))
    (extClass_comp : ∀ {S : ShortComplex C} (hS : S.ShortExact) {N : C} {n : ℕ}
      (x : Ext.{w'} (F.obj S.X₁) (F.obj N) n),
      t (M := S.X₃) ((hS.extClass.mapExactFunctor F).comp x (add_comm 1 n)) =
        hS.extClass.comp (t x) (add_comm 1 n))
    {M N : C} {n : ℕ} (x : Ext.{w'} (F.obj M) (F.obj N) n) :
    t x = extTransfer k adj τ M N n x := by
  induction n generalizing M with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [mk₀, extTransfer_mk₀]
  | succ n ih =>
    let S := ShortComplex.mk (kernel.ι (Projective.π M)) (Projective.π M) (kernel.condition _)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel _ }
    have : Projective (S.map F).X₂ :=
      F.projective_obj_of_projective (X := Projective.over M) inferInstance
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (hS.map_of_exact F) _ x
      (Ext.eq_zero_of_projective _) (add_comm 1 n)
    rw [← Ext.mapExactFunctor_extClass] at hy
    rw [← hy]
    have h : hS.extClass.comp (t y) (add_comm 1 n) =
        hS.extClass.comp (extTransfer k adj τ S.X₁ N n y) (add_comm 1 n) :=
      congrArg (fun z => Ext.comp _ z _) (ih y)
    exact (extClass_comp hS y).trans (h.trans (comp_extTransfer adj τ _ y _).symm)

end Transfer

section ExactAdjoint

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [G.Additive]

/-- A right adjoint which preserves epimorphisms is exact. -/
theorem preservesFiniteColimits_of_adjunction (adj : F ⊣ G) [G.PreservesEpimorphisms] :
    PreservesFiniteColimits G := by
  have := adj.rightAdjoint_preservesLimits
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  have := hS.epi_g
  exact ⟨((Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).1 inferInstance S hS).1,
    inferInstance⟩

end ExactAdjoint

section Algebra

open ModuleCat
open scoped ModuleCat.Algebra

variable {k K H : Type u} [CommRing k] [Ring K] [Ring H] [Algebra k K] [Algebra k H]
  (ι : K →ₐ[k] H)

instance : (coextendScalars.{u, u, u} ι.toRingHom).Additive where
  map_add := by
    intros
    ext
    rfl

/-- The coextension of modules along a map of `k`-algebras is `k`-linear. -/
instance : (coextendScalars.{u, u, u} ι.toRingHom).Linear k where
  map_smul {M N} f r := by
    ext x : 2
    refine CoextendScalars.ext (LinearMap.ext fun (s : H) => ?_)
    have h₁ : (s * algebraMap k H r : H) = ι (algebraMap k K r) * s := by
      rw [ι.commutes, Algebra.commutes]
    have h₂ : x (ι (algebraMap k K r) * s : H) = algebraMap k K r • x s :=
      (CoextendScalars.equiv _ _ x).map_smul (algebraMap k K r) s
    change algebraMap k K r • f (x s) = f (x (s * algebraMap k H r : H))
    rw [h₁, h₂, map_smul]

/-- The coextension is exact when the restriction preserves projective modules, for instance when
`H` is a projective module over a subalgebra `K`. -/
theorem preservesFiniteColimits_coextendScalars
    [(restrictScalars.{u} ι.toRingHom).PreservesProjectiveObjects] :
    PreservesFiniteColimits (coextendScalars.{u, u, u} ι.toRingHom) :=
  have := Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
    (restrictCoextendScalarsAdj.{u, u, u} ι.toRingHom)
  preservesFiniteColimits_of_adjunction (restrictCoextendScalarsAdj ι.toRingHom)

/-- Relative traces for modules over an algebra and a subalgebra extend to the groups `Ext`. -/
example [(restrictScalars.{u} ι.toRingHom).PreservesProjectiveObjects]
    (tr : ∀ {M N : ModuleCat.{u} H}, ((restrictScalars ι.toRingHom).obj M ⟶
      (restrictScalars ι.toRingHom).obj N) → (M ⟶ N))
    (map_comp : ∀ {L M N : ModuleCat.{u} H} (a : L ⟶ M) (f : (restrictScalars ι.toRingHom).obj M ⟶
      (restrictScalars ι.toRingHom).obj N),
        tr ((restrictScalars ι.toRingHom).map a ≫ f) = a ≫ tr f)
    (comp_map : ∀ {L M N : ModuleCat.{u} H} (f : (restrictScalars ι.toRingHom).obj L ⟶
      (restrictScalars ι.toRingHom).obj M) (b : M ⟶ N),
        tr (f ≫ (restrictScalars ι.toRingHom).map b) = tr f ≫ b) :
    have := preservesFiniteColimits_coextendScalars ι
    ∃ τ : restrictScalars ι.toRingHom ⋙ coextendScalars.{u, u, u} ι.toRingHom ⟶ 𝟭 _,
      ∀ {M N : ModuleCat.{u} H} (f : (restrictScalars ι.toRingHom).obj M ⟶
        (restrictScalars ι.toRingHom).obj N),
        extTransfer k (restrictCoextendScalarsAdj ι.toRingHom) τ M N 0 (.mk₀ f) = .mk₀ (tr f) :=
  have := preservesFiniteColimits_coextendScalars ι
  exists_extTransfer_mk₀_eq _ tr map_comp comp_map

end Algebra

section Group

variable {k G : Type} [CommRing k] [Group G] (P : Subgroup G)

instance : (Rep.coindFunctor.{0} k P.subtype).Additive where
  map_add := by
    intros
    ext
    rfl

instance : (Rep.coindFunctor.{0} k P.subtype).Linear k where
  map_smul f r := by
    ext
    rfl

instance : PreservesFiniteColimits (Rep.coindFunctor.{0} k P.subtype) :=
  preservesFiniteColimits_of_adjunction (Rep.resCoindAdjunction k P.subtype)

variable [P.FiniteIndex]

/-- The map `φ ↦ ∑ s φ(s⁻¹)` from the representation coinduced from a subgroup of finite index, as
the relative trace of the evaluation at the unit. -/
noncomputable def cosetSum (N : Rep.{0} k G) :
    (Rep.coindFunctor k P.subtype).obj (Rep.res P.subtype N) ⟶ N :=
  Rep.ofHom (relativeTrace _ N.ρ P
    ((Rep.resCoindAdjunction k P.subtype).counit.app (Rep.res P.subtype N)).hom)

theorem cosetSum_apply [Fintype (G ⧸ P)] {r : G ⧸ P → G} (hr : ∀ q, (r q : G ⧸ P) = q)
    (N : Rep.{0} k G) (φ : (Rep.coindFunctor k P.subtype).obj (Rep.res P.subtype N)) :
    (cosetSum P N).hom φ = ∑ q, N.ρ (r q) (φ.1 (r q)⁻¹) :=
  (relativeTrace_apply P _ hr φ).trans (Finset.sum_congr rfl fun q _ =>
    congrArg (fun g => N.ρ (r q) (φ.1 g)) (one_mul (r q)⁻¹))

/-- The sum over the cosets is natural. -/
noncomputable def cosetSumNat :
    Rep.resFunctor P.subtype ⋙ Rep.coindFunctor k P.subtype ⟶ 𝟭 (Rep.{0} k G) where
  app := cosetSum P
  naturality M N f := by
    let := P.fintypeQuotientOfFiniteIndex
    ext φ
    refine (cosetSum_apply P Quotient.out_eq' N _).trans ?_
    refine Eq.trans ?_ (congrArg f.hom (cosetSum_apply P Quotient.out_eq' M φ)).symm
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => (f.hom.isIntertwining _ _ _ _).symm

variable [HasExt.{w} (Rep.{0} k G)] [HasExt.{w'} (Rep.{0} k P)] {M N : Rep.{0} k G}

/-- In degree zero the transfer of a subgroup `P` of finite index maps a `P`-linear map `f` to the
sum of the maps `s f s⁻¹`. -/
theorem extTransfer_group_mk₀ (f : Rep.res P.subtype M ⟶ Rep.res P.subtype N) :
    extTransfer k (Rep.resCoindAdjunction k P.subtype) (cosetSumNat P) M N 0 (.mk₀ f) =
      .mk₀ (Rep.ofHom (relativeTrace M.ρ N.ρ P f.hom)) := by
  let := P.fintypeQuotientOfFiniteIndex
  rw [extTransfer_mk₀]
  congr 1
  ext m
  exact (cosetSum_apply P Quotient.out_eq' N _).trans
    (relativeTrace_apply P f.hom Quotient.out_eq' m).symm

/-- The transfer of the restriction of a class is the class multiplied by the index. -/
theorem extTransfer_group_restrict {n : ℕ} (a : Ext.{w} M N n) :
    extTransfer k (Rep.resCoindAdjunction k P.subtype) (cosetSumNat P) M N n
      (a.mapExactFunctor (Rep.resFunctor P.subtype)) = (P.index : k) • a := by
  let := P.fintypeQuotientOfFiniteIndex
  have h : (Rep.resCoindAdjunction k P.subtype).unit.app M ≫ cosetSum P M =
      (P.index : k) • 𝟙 M := by
    ext m
    refine (cosetSum_apply P Quotient.out_eq' M _).trans ?_
    have h (q : G ⧸ P) : M.ρ q.out (M.ρ q.out⁻¹ m) = m := by simp
    refine (Finset.sum_congr rfl fun q _ => h q).trans ?_
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul k]
    rfl
  rw [extTransfer_mapExactFunctor]
  refine (congrArg (fun f => (Ext.mk₀ f).comp a (zero_add n)) h).trans ?_
  rw [Ext.mk₀_smul, Ext.smul_comp]
  exact congrArg _ (Ext.mk₀_id_comp a)

/-- The index of `P` annihilates the classes whose restriction to `P` vanishes. -/
theorem index_smul_eq_zero {n : ℕ} (a : Ext.{w} M N n)
    (h : a.mapExactFunctor (Rep.resFunctor P.subtype) = (0 : Ext.{w'} _ _ n)) :
    (P.index : k) • a = 0 := by
  rw [← extTransfer_group_restrict.{w, w'} P, h, map_zero]

end Group

end Published3.ExtTransfer
