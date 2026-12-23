import Canon.Published2.Equivariantization.RepObjects
import Canon.TensorCat.Gauging.RepEmbedding.Sanity

/-!
# Tests for the copy of the representations in an equivariantization

* `essImage_eq`: when the endomorphisms of the unit object are the scalars, as in a fusion category,
  the objects are the representations of the group, embedded by `V ↦ V ⊗ 𝟙`.
* `repObjects_unit`, `not_repObjects_line`: the unit object, and a line of non-trivial degree in the
  graded vector spaces of the group with two elements.
-/

namespace Published2.Equivariantization.RepObjectsSanity

open CategoryTheory Limits MonoidalCategory TensorCat TensorCat.Equivariant TensorCat.Gauging
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] {T : GroupAction G C}

/-- An equivariant object is a direct sum of copies of the unit object when some morphisms from the
unit object to it are the inclusions of a direct sum. -/
theorem repObjects_iff (X : Equivariant T) : repObjects T X ↔
    ∃ (n : ℕ) (ι : Fin n → (𝟙_ C ⟶ X.obj)) (π : Fin n → (X.obj ⟶ 𝟙_ C)),
      (∀ i j, ι i ≫ π j = if i = j then 𝟙 (𝟙_ C) else 0) ∧ ∑ i, π i ≫ ι i = 𝟙 X.obj := by
  constructor
  · rintro ⟨n, b, ⟨hb⟩, ⟨e⟩⟩
    refine ⟨n, fun i ↦ b.ι i ≫ e.inv, fun i ↦ e.hom ≫ b.π i, fun i j ↦ ?_, ?_⟩
    · rw [Category.assoc, Iso.inv_hom_id_assoc, b.ι_π]
      split_ifs <;> rfl
    · have h : e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv = 𝟙 X.obj := by
        rw [IsBilimit.total hb, Category.id_comp, e.hom_inv_id]
      simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] using h
  · rintro ⟨n, ι, π, h, hid⟩
    exact ⟨n, ⟨X.obj, π, ι, fun i j ↦ (h i j).trans (by split_ifs <;> rfl)⟩,
      ⟨isBilimitOfTotal _ hid⟩, ⟨Iso.refl _⟩⟩

/-- The values of an embedding of the representations are direct sums of copies of the unit
object. -/
theorem isUnitMultiple_of_isRepEmbeddingVia {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal]
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (F.obj V).obj)} (he : IsRepEmbeddingVia F e)
    (V : Rep.FinDim k G) : IsUnitMultiple (e V) := by
  have : Module.Finite k V.obj.V := V.property
  let b := Module.finBasis k V.obj.V
  choose π hπ using fun i ↦ (he.2.1 V (𝟙_ C)).2
    ((LinearMap.toSpanSingleton k _ (𝟙 (𝟙_ C))).comp (b.coord i))
  have h : ∀ i x, e V x ≫ π i = b.coord i x • 𝟙 (𝟙_ C) := fun i x ↦ LinearMap.congr_fun (hπ i) x
  refine ⟨_, b, π, fun i j ↦ ?_, (he.2.1 V _).1 (LinearMap.ext fun x ↦ ?_)⟩
  · rw [h, b.coord_apply, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · change e V x ≫ ∑ i, π i ≫ e V (b i) = e V x ≫ 𝟙 _
    rw [Preadditive.comp_sum, Category.comp_id]
    simp only [← Category.assoc, h, Linear.smul_comp, Category.id_comp, ← map_smul, ← map_sum,
      Module.Basis.coord_apply, b.sum_repr]

/-- When the endomorphisms of the unit object are the scalars, as in a fusion category, the objects
are the representations of the group, embedded by `V ↦ V ⊗ 𝟙`. -/
theorem essImage_eq [∀ g, (T.F g).Additive] [∀ g, Functor.Linear k (T.F g)]
    {F : Rep.FinDim k G ⥤ Equivariant T} [F.Monoidal] (hF : IsRepEmbedding F)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) : F.essImage = repObjects T := by
  obtain ⟨e, he⟩ := hF
  ext X
  rw [repObjects_iff]
  constructor
  · rintro ⟨V, ⟨i⟩⟩
    obtain ⟨n, b, π, h, hid⟩ := isUnitMultiple_of_isRepEmbeddingVia he V
    refine ⟨n, fun j ↦ e V (b j) ≫ i.hom.1, fun j ↦ i.inv.1 ≫ π j, fun j j' ↦ ?_, ?_⟩
    · have h2 : i.hom.1 ≫ i.inv.1 = 𝟙 _ := congrArg Subtype.val i.hom_inv_id
      rw [Category.assoc, reassoc_of% h2, h]
    · have h2 : i.inv.1 ≫ i.hom.1 = 𝟙 _ := congrArg Subtype.val i.inv_hom_id
      have h3 : i.inv.1 ≫ (∑ j, π j ≫ e V (b j)) ≫ i.hom.1 = 𝟙 X.obj := by
        rw [hid, Category.id_comp, h2]
      simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc] using h3
  · rintro ⟨n, ι, π, h, hid⟩
    -- the space of morphisms from the unit object, in coordinates
    let b := Pi.basisFun k (Fin n)
    let κ : (Fin n → k) →ₗ[k] (𝟙_ C ⟶ X.obj) := b.constr k ι
    have hκ : IsUnitMultiple κ := ⟨n, b, π, by simpa [κ] using h, by simpa [κ] using hid⟩
    let K := LinearEquiv.ofBijective κ (hκ.bijective h1)
    let L : G → ((𝟙_ C ⟶ X.obj) →ₗ[k] (𝟙_ C ⟶ X.obj)) := fun g ↦
      { toFun := fun x ↦ ε (T.F g) ≫ (T.F g).map x ≫ (X.u g).hom
        map_add' := fun x y ↦ by simp
        map_smul' := fun a x ↦ by simp [Functor.map_smul] }
    have hLinj : ∀ g, Function.Injective (L g) := fun g x y hxy ↦ (T.F g).map_injective
      ((cancel_mono (X.u g).hom).1 ((cancel_epi (ε (T.F g))).1 hxy))
    have hLmul : ∀ g h x, L (g * h) x = L g (L h x) := by
      intro g h x
      change ε (T.F (g * h)) ≫ (T.F (g * h)).map x ≫ (X.u (g * h)).hom =
        ε (T.F g) ≫ (T.F g).map (ε (T.F h) ≫ (T.F h).map x ≫ (X.u h).hom) ≫ (X.u g).hom
      have h2 : ε (T.F h ⋙ T.F g) ≫ (T.γ g h).hom.app (𝟙_ C) = ε (T.F (g * h)) :=
        NatTrans.IsMonoidal.unit
      have h3 := (T.γ g h).hom.naturality x
      rw [← h2, Category.assoc, ← reassoc_of% h3, ← X.comm, Functor.LaxMonoidal.comp_ε]
      simp
    have hL1 : ∀ x, L 1 x = x := fun x ↦ hLinj 1 (by rw [← hLmul, mul_one])
    let ρ : Representation k G (Fin n → k) :=
      { toFun := fun g ↦ K.symm.toLinearMap ∘ₗ L g ∘ₗ K.toLinearMap
        map_one' := LinearMap.ext fun x ↦ by simp [hL1]
        map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by simp [hLmul] }
    let V : Rep.FinDim k G := ⟨Rep.of ρ, Module.Finite.pi⟩
    have hκX : IsEquivariantVec T X (fun g ↦ V.obj.ρ g) κ := fun g x ↦ by
      have h2 : κ (V.obj.ρ g x) = L g (κ x) := K.apply_symm_apply _
      rw [h2]
      change _ = η (T.F g) ≫ ε (T.F g) ≫ (T.F g).map (κ x) ≫ (X.u g).hom
      rw [Functor.Monoidal.η_ε_assoc]
    have heV := isUnitMultiple_of_isRepEmbeddingVia he V
    have heF : IsEquivariantVec T (F.obj V) (fun g ↦ V.obj.ρ g) (e V) := fun g x ↦ by
      rw [← he.2.2.1 V g x, Functor.Monoidal.η_ε_assoc]
    refine ⟨V, ⟨isoMk ⟨heV.desc κ, hκ.desc (e V), heV.hom_ext fun x ↦ ?_, hκ.hom_ext fun x ↦ ?_⟩
      (heF.isHom hκX heV _ LinearMap.id (fun x ↦ heV.fac κ x) fun _ _ ↦ rfl)⟩⟩
    · rw [heV.fac_assoc, hκ.fac, Category.comp_id]
    · rw [hκ.fac_assoc, heV.fac, Category.comp_id]

/-- The unit object is a sum of one copy of the unit object. -/
theorem repObjects_unit : repObjects T (𝟙_ (Equivariant T)) :=
  (repObjects_iff _).2 ⟨1, fun _ ↦ 𝟙 _, fun _ ↦ 𝟙 _, fun i j ↦ by simp [Subsingleton.elim i j],
    by simp⟩

open VecG groupCohomology in
/-- In the graded vector spaces of the group with two elements, on which the group acts by
conjugation, the line of non-trivial degree is no sum of copies of the unit object. -/
theorem not_repObjects_line :
    ¬ repObjects (BraidedGCrossedFusion.vecGObj ℚ ℤˣ).crossed.action (lineWith (-1) 1) := fun h ↦ by
  obtain ⟨n, ι, π, -, hid⟩ := (repObjects_iff _).1 h
  refine id_single_ne_zero (-1 : ℤˣ) (hid.symm.trans (Finset.sum_eq_zero fun i _ ↦ ?_))
  have h0 : ι i = 0 := single_hom_eq_zero (show (1 : ℤˣ) ≠ -1 by decide) _
  rw [h0, comp_zero]

end Published2.Equivariantization.RepObjectsSanity
