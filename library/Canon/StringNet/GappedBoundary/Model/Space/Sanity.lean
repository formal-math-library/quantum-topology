import Canon.Lemmas.Checks.ForcedMeasurement
import Canon.Lemmas.FurtherNotions.GappedBoundary.GroupLabels
import Canon.Lemmas.FurtherNotions.GappedBoundary.RegularDimension
import Canon.Lemmas.FurtherNotions.GappedBoundary.TreeInner
import Canon.Lemmas.StringNet.GappedBoundary.VecGModel
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.ModuleCategoryInstances
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Canon.Lemmas.TensorCat.VecG.PositiveSpherical
import Canon.Lemmas.TensorCat.VecG.ScalarDimSum
import Canon.StringNet.GappedBoundary.Model.Space

/-!
# Tests for the Hilbert space of the Levin–Wen model with a gapped boundary

* Labels in a group: a vertex has one state when its labels multiply and none otherwise; when the
  labels of a group `H` act on those of `G` through `φ : H → G`, the boundary labels have the
  dimension `√|ker φ|`, and the space has the dimension of its `|H|` labels of the bulk and `|G|` at
  the boundary.
* Dimensions of boundary labels: those of the bulk when `C` acts on itself, and in general those of
  a trace on the module category.
* Inner products of spins: the formula of the source, with the trace of `η ∘ ξ†` over the root of
  the three dimensions; a vertex on which an edge with the unit label ends is a unit vector;
  `F`-moves in the bulk and at the boundary are unitary; the identity of `b ⊗ c` is a sum over an
  orthonormal basis.
* The space: the labellings of the edges and vertices are an orthonormal basis, and the inner
  product is the only one with its values on products.
-/

noncomputable section

namespace StringNet.SurfaceSpaceSanity

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory SurfaceLattice
open TensorCat.GappedBoundary FurtherNotions.GappedBoundary
open PivotalCategoryB (scalarDim scalarTrace)
open scoped TensorProduct ComplexOrder ComplexConjugate

attribute [local instance 2000] IsFusion.toIsMultifusion IsMultifusion.toIsMultitensor
  IsMultitensor.toIsLocallyFinite

/-! ### Orthonormal families -/

section Orthonormal

variable {F : Type*} [AddCommGroup F] [Module ℂ F] (c : InnerProductSpace.Core ℂ F)

open Classical in
/-- A family of vectors is orthonormal for an inner product. -/
def IsOrthonormal {ι : Type*} (b : ι → F) : Prop :=
  ∀ x y, c.inner (b x) (b y) = if x = y then 1 else 0

/-- A space with one dimension when `p` holds and none otherwise has an orthonormal basis with one
member when `p` holds and none otherwise. -/
theorem exists_isOrthonormal [Module.Finite ℂ F] {p : Prop} [Decidable p]
    (h : Module.finrank ℂ F = if p then 1 else 0) :
    ∃ b : Module.Basis (PLift p) ℂ F, IsOrthonormal c b := by
  let _ : NormedAddCommGroup F := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ F := .ofCore c.toCore
  have hp : Fintype.card (Fin (Module.finrank ℂ F)) = Fintype.card (PLift p) := by
    rw [Fintype.card_fin, h]
    split_ifs with hp
    · exact (Fintype.card_eq_one_iff.2 ⟨⟨hp⟩, fun _ => rfl⟩).symm
    · exact (Fintype.card_eq_zero_iff.2 ⟨fun x => hp x.down⟩).symm
  let b := (stdOrthonormalBasis ℂ F).reindex (Fintype.equivOfCardEq hp)
  exact ⟨b.toBasis, fun x y => by
    rw [b.coe_toBasis]
    convert orthonormal_iff_ite.1 b.orthonormal x y⟩

end Orthonormal

/-! ### Labels in a group -/

section Group

open VecG groupCohomology

variable {G H : Type} [Group G] [Group H] {ω : mulCocycles₃ G ℂˣ} {ωH : mulCocycles₃ H ℂˣ}

open Classical in
/-- For labels in a group a vertex of the bulk has one state when they multiply, the left one first,
and none otherwise. -/
theorem finrank_bulkSpin_group (split : Bool) (g h l : G) :
    Module.finrank ℂ (bulkSpin ℂ split (single ℂ ω g) (single ℂ ω h) (single ℂ ω l)) =
      if g = h * l then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) h l
  cases split
  · exact (Linear.homCongr ℂ e (Iso.refl _)).finrank_eq.trans
      ((finrank_single_hom_single _ _).trans (if_congr eq_comm rfl rfl))
  · exact (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq.trans (finrank_single_hom_single _ _)

open Classical in
/-- A vertex at a boundary with labels in `G`, on which the labels of the bulk act through
`φ : H → G`, has one state when `φ x` times the label of one boundary edge is that of the other, and
none otherwise. -/
theorem finrank_boundarySpin_group (φ : CocycleHom ωH ω) (split : Bool) (x : H) (m n : G) :
    Module.finrank ℂ (boundarySpin (M := RestrictAlong (pushforward φ) (VecG ℂ ω)) ℂ split
      (single ℂ ωH x) (single ℂ ω m) (single ℂ ω n)) =
      if (if split then m = φ.toMonoidHom x * n else n = φ.toMonoidHom x * m) then 1 else 0 := by
  cases split
  · obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) (φ.toMonoidHom x) m
    exact (Linear.homCongr ℂ e (Iso.refl (single ℂ ω n))).finrank_eq.trans
      ((finrank_single_hom_single _ _).trans (if_congr eq_comm rfl rfl))
  · obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) (φ.toMonoidHom x) n
    exact (Linear.homCongr ℂ (Iso.refl (single ℂ ω m)) e).finrank_eq.trans
      (finrank_single_hom_single _ _)

attribute [local instance] isModuleCategory_pushforward simple_single_pushforward

/-- At a boundary with labels in `G`, on which the labels of the bulk act through `φ : H → G`, the
labels have the dimension `√|ker φ|`. -/
theorem boundaryDim_group [Finite H] (φ : CocycleHom ωH ω) (g : G) :
    boundaryDim (VecG ℂ ωH) (M := RestrictAlong (pushforward φ) (VecG ℂ ω)) (single ℂ ω g) =
      √(Nat.card φ.toMonoidHom.ker) := by
  classical
  have := Fintype.ofFinite H
  refine congrArg Real.sqrt ?_
  rw [← finsum_comp_equiv (simpleClassEquiv ℂ ωH), finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [scalarDim_out, norm_one, one_mul]
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso ℂ ωH h
  obtain ⟨f⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) (φ.toMonoidHom h) g
  have h1 := (Linear.homCongr ℂ (((pushforward φ).mapIso e ⊗ᵢ Iso.refl (single ℂ ω g)) ≪≫ f)
    (Iso.refl (single ℂ ω g))).finrank_eq
  rw [finrank_single_hom_single] at h1
  refine (congrArg Nat.cast h1).trans ?_
  simp [MonoidHom.mem_ker]

attribute [local instance] single_simple isCStarFusion_vecG isCStarModuleCategory_pushforward

/-- The spins of a vertex of the bulk with labels in a group have an orthonormal basis with one
member when the labels multiply, the left one first, and none otherwise. -/
theorem exists_basis_bulkSpin_group [Finite G] [IsUnitaryCocycle ω] (split : Bool) (g h l : G) :
    ∃ b : Module.Basis (PLift (g = h * l)) ℂ
      (bulkSpin ℂ split (single ℂ ω g) (single ℂ ω h) (single ℂ ω l)),
      IsOrthonormal (bulkSpinInner split (single ℂ ω g) (single ℂ ω h) (single ℂ ω l)) b := by
  classical
  exact exists_isOrthonormal _ (finrank_bulkSpin_group split g h l)

/-- The spins of a vertex at a boundary with labels in `G`, on which the labels of the bulk act
through `φ : H → G`, have an orthonormal basis with one member when `φ x` times the label of one
boundary edge is that of the other, and none otherwise. -/
theorem exists_basis_boundarySpin_group [Finite G] [Finite H] [IsUnitaryCocycle ω]
    [IsUnitaryCocycle ωH] (φ : CocycleHom ωH ω) (split : Bool) (x : H) (m n : G) :
    ∃ b : Module.Basis
      (PLift (if split then m = φ.toMonoidHom x * n else n = φ.toMonoidHom x * m)) ℂ
      (boundarySpin (M := RestrictAlong (pushforward φ) (VecG ℂ ω)) ℂ split (single ℂ ωH x)
        (single ℂ ω m) (single ℂ ω n)),
      IsOrthonormal (boundarySpinInner (M := RestrictAlong (pushforward φ) (VecG ℂ ω)) split
        (single ℂ ωH x) (single ℂ ω m) (single ℂ ω n)) b := by
  classical
  have := finite_boundarySpin (M := RestrictAlong (pushforward φ) (VecG ℂ ω)) ℂ split
    (single ℂ ωH x) (single ℂ ω m) (single ℂ ω n)
  exact exists_isOrthonormal _ (finrank_boundarySpin_group φ split x m n)

/-- Over all labels a vertex at a boundary has as many states as there are pairs of a label of the bulk and one of
the boundary. -/
theorem sum_finrank_boundarySpin_group [Fintype G] [Fintype H] (φ : CocycleHom ωH ω)
    [Fintype (SimpleClass (VecG ℂ ωH))]
    [Fintype (SimpleClass (RestrictAlong (pushforward φ) (VecG ℂ ω)))] (split : Bool) :
    ∑ t : SimpleClass (VecG ℂ ωH) × SimpleClass (RestrictAlong (pushforward φ) (VecG ℂ ω)) ×
        SimpleClass (RestrictAlong (pushforward φ) (VecG ℂ ω)),
      Module.finrank ℂ (boundarySpin ℂ split t.1.out t.2.1.out t.2.2.out) =
        Fintype.card H * Fintype.card G := by
  classical
  let s : G ≃ SimpleClass (RestrictAlong (pushforward φ) (VecG ℂ ω)) := simpleClassEquiv ℂ ω
  rw [← ((simpleClassEquiv ℂ ωH).prodCongr (s.prodCongr s)).sum_comp]
  refine (Finset.sum_congr rfl fun p _ => (?_ : _ = if (if split then p.2.1 =
    φ.toMonoidHom p.1 * p.2.2 else p.2.2 = φ.toMonoidHom p.1 * p.2.1) then 1 else 0)).trans ?_
  · obtain ⟨x, m, n⟩ := p
    obtain ⟨ex⟩ := nonempty_out_simpleClassEquiv_iso ℂ ωH x
    obtain ⟨em⟩ := nonempty_out_simpleClassEquiv_iso ℂ ω m
    obtain ⟨en⟩ := nonempty_out_simpleClassEquiv_iso ℂ ω n
    refine Eq.trans ?_ (finrank_boundarySpin_group φ split x m n)
    cases split
    · exact (Linear.homCongr ℂ ((pushforward φ).mapIso ex ⊗ᵢ em) en).finrank_eq
    · exact (Linear.homCongr ℂ em ((pushforward φ).mapIso ex ⊗ᵢ en)).finrank_eq
  · cases split
    · simp only [Bool.false_eq_true, if_false, Fintype.sum_prod_type]
      simp
    · simp only [if_true, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
      simp

/-- With labels in a finite group `H` in the bulk and in a finite group `G` at the boundary, on which
those of the bulk act through `φ : H → G`, a bulk edge has `|H|` states, a boundary edge `|G|`, a
bulk vertex `|H|²` and a boundary vertex `|H| |G|`. -/
theorem finrank_space_group [Fintype G] [Fintype H] (φ : CocycleHom ωH ω) {V W E : Type*}
    [Fintype V] [Fintype W] [Fintype E] (L : SurfaceLattice V W E) :
    Module.finrank ℂ (L.Space ℂ (VecG ℂ ωH) (RestrictAlong (pushforward φ) (VecG ℂ ω))) =
      Fintype.card H ^ Fintype.card E * Fintype.card G ^ Fintype.card W *
        ((Fintype.card H ^ 2) ^ Fintype.card V *
          (Fintype.card H * Fintype.card G) ^ Fintype.card W) := by
  classical
  have : IsLocallyFinite ℂ (RestrictAlong (pushforward φ) (VecG ℂ ω)) :=
    (isModuleCategory_pushforward φ).toIsLocallyFinite
  let s : G ≃ SimpleClass (RestrictAlong (pushforward φ) (VecG ℂ ω)) := simpleClassEquiv ℂ ω
  let _ := Fintype.ofEquiv H (simpleClassEquiv ℂ ωH)
  let _ := Fintype.ofEquiv G s
  rw [L.finrank_space, Finset.prod_congr rfl fun v _ =>
    GappedBoundary.sum_finrank_bulkSpin_vecG (ω := ωH) (L.split v), Finset.prod_congr rfl fun w _ =>
    sum_finrank_boundarySpin_group φ (L.boundarySplit w),
    ← Fintype.card_congr (simpleClassEquiv ℂ ωH), ← Fintype.card_congr s]
  simp

end Group

/-! ### Spins in the bulk -/

section BulkSpin

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C]

/-- The trace of an endomorphism of a simple object with positive dimension. -/
theorem scalarTrace_simple [MonoidalPreadditive C] [MonoidalLinear ℂ C] {a : C} [Simple a]
    (ha : 0 < scalarDim ℂ a) (f : a ⟶ a) : scalarTrace ℂ f = ‖scalarDim ℂ a‖ * endScalar ℂ f := by
  conv_lhs => rw [← endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ a) f,
    PivotalCategoryB.scalarTrace_smul ℂ IsFusion.unit_end, mul_comm]
  rw [← Complex.eq_coe_norm_of_nonneg ha.le]
  rfl

variable [DaggerCategory C] [IsCStarFusion C] {a b c : C} [Simple a] [Simple b] [Simple c]

section Trace

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The formula of the source at a vertex that splits: `⟨ξ, η⟩` is the trace of `η ∘ ξ†` divided by
`√(d_a d_b d_c)`. -/
theorem bulkSpinInner_eq_trace (ha : 0 < scalarDim ℂ a) (ξ η : a ⟶ b ⊗ c) :
    (bulkSpinInner true a b c).inner ξ η = scalarTrace ℂ (dagger ξ ≫ η) /
      (√(‖scalarDim ℂ a‖ * ‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖) : ℝ) := by
  change ((‖scalarDim ℂ a‖ / _ : ℝ) : ℂ) * endScalar ℂ (η ≫ dagger ξ) = _
  rw [PivotalCategoryB.scalarTrace_comp_comm, scalarTrace_simple ha, Complex.ofReal_div]
  ring

/-- The formula of the source at a vertex that merges. -/
theorem bulkSpinInner_merge_eq_trace (ha : 0 < scalarDim ℂ a) (ξ η : b ⊗ c ⟶ a) :
    (bulkSpinInner false a b c).inner ξ η = scalarTrace ℂ (dagger ξ ≫ η) /
      (√(‖scalarDim ℂ a‖ * ‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖) : ℝ) := by
  change ((‖scalarDim ℂ a‖ / _ : ℝ) : ℂ) * endScalar ℂ (dagger ξ ≫ dagger (dagger η)) = _
  rw [dagger_dagger, scalarTrace_simple ha, Complex.ofReal_div]
  ring

/-- A vertex on which an edge with the unit label ends from the left is a unit vector. -/
theorem bulkSpinInner_leftUnitor [Simple (𝟙_ C)] :
    (bulkSpinInner true a (𝟙_ C) a).inner (λ_ a).inv (λ_ a).inv = 1 := by
  change ((‖scalarDim ℂ a‖ / √(‖scalarDim ℂ a‖ * ‖scalarDim ℂ (𝟙_ C)‖ * ‖scalarDim ℂ a‖) : ℝ) : ℂ) *
    endScalar ℂ ((λ_ a).inv ≫ dagger (λ_ a).inv) = 1
  have h : dagger (λ_ a).inv = (λ_ a).hom := by
    rw [← IsUnitaryFusion.dagger_leftUnitor, dagger_dagger]
  have h1 : scalarDim ℂ (𝟙_ C) = 1 := PivotalCategoryB.scalarDim_unit ℂ IsFusion.unit_end
  have h2 := norm_scalarDim_pos a
  rw [h, Iso.inv_hom_id, endScalar_id ℂ (id_nonzero a), h1, norm_one, mul_one, mul_one,
    Real.sqrt_mul_self h2.le, div_self h2.ne', Complex.ofReal_one]

end Trace

/-- The decomposition of the identity of `b ⊗ c` over an orthonormal basis of the spins of every
label, with the coefficients of the source. -/
theorem sum_orthonormal [Fintype (SimpleClass C)] {ι : SimpleClass C → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (α : ∀ i, Module.Basis (ι i) ℂ (i.out ⟶ b ⊗ c))
    (hα : ∀ i x y, (bulkSpinInner true i.out b c).inner (α i x) (α i y) = if x = y then 1 else 0) :
    ∑ i, ∑ x, (√(‖scalarDim ℂ i.out‖ / (‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖)) : ℂ) •
      (dagger (α i x) ≫ α i x) = 𝟙 (b ⊗ c) := by
  classical
  obtain ⟨d⟩ := nonempty_isometricDecomposition (b ⊗ c)
  refine d.hom_ext fun a => ?_
  have hb := norm_scalarDim_pos b
  have hc := norm_scalarDim_pos c
  have key (i : SimpleClass C) (u : i.out ⟶ b ⊗ c) :
      ∑ x, (√(‖scalarDim ℂ i.out‖ / (‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖)) : ℂ) •
        (u ≫ dagger (α i x) ≫ α i x) = u := by
    have hi := norm_scalarDim_pos i.out
    have hw : ‖scalarDim ℂ i.out‖ / √(‖scalarDim ℂ i.out‖ * ‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖) =
        √(‖scalarDim ℂ i.out‖ / (‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖)) := by
      rw [mul_assoc, Real.sqrt_mul hi.le, Real.sqrt_div hi.le, ← div_div, Real.div_sqrt]
    have hx (x : ι i) : (√(‖scalarDim ℂ i.out‖ / (‖scalarDim ℂ b‖ * ‖scalarDim ℂ c‖)) : ℂ) •
        (u ≫ dagger (α i x) ≫ α i x) = (α i).repr u x • α i x := by
      have h1 : (bulkSpinInner true i.out b c).inner (α i x) u = (α i).repr u x := by
        let f : (i.out ⟶ b ⊗ c) →ₗ[ℂ] ℂ :=
          { toFun := (bulkSpinInner true i.out b c).inner (α i x)
            map_add' := (bulkSpinInner true i.out b c).inner_add_right' (α i x)
            map_smul' := fun r v => (bulkSpinInner true i.out b c).inner_smul_right' (α i x) v r }
        change f u = _
        conv_lhs => rw [← (α i).sum_repr u]
        rw [map_sum, Finset.sum_eq_single x, map_smul]
        · exact (congrArg _ ((hα i x x).trans (if_pos rfl))).trans (mul_one _)
        · intro y _ hy
          rw [map_smul]
          exact (congrArg _ ((hα i x y).trans (if_neg hy.symm))).trans (mul_zero _)
        · exact fun h => absurd (Finset.mem_univ _) h
      rw [← h1]
      change _ = (((‖scalarDim ℂ i.out‖ / _ : ℝ) : ℂ) * endScalar ℂ (u ≫ dagger (α i x))) • α i x
      rw [hw, mul_smul, ← Category.assoc]
      congr 1
      conv_lhs => rw [← endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ i.out)
        (u ≫ dagger (α i x)), Linear.smul_comp, Category.id_comp]
    rw [Finset.sum_congr rfl fun x _ => hx x, (α i).sum_repr]
  rw [Preadditive.comp_sum, Category.comp_id, Finset.sum_eq_single (d.cls a)]
  · rw [Preadditive.comp_sum]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (key _ (d.v a))
    rw [Linear.comp_smul]
  · intro i _ hi
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Linear.comp_smul, ← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne hi.symm (_ ≫ _),
      Limits.zero_comp, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The inner products of the two vertices of a diagram in which `j` and `i` come from one edge, in
terms of its morphism. -/
theorem inner_mul_inner_left {i j k m n : C} [Simple i] [Simple j] [Simple k] [Simple m] [Simple n]
    (α α' : k ⟶ j ⊗ i) (β β' : n ⟶ k ⊗ m) :
    (bulkSpinInner true k j i).inner α α' * (bulkSpinInner true n k m).inner β β' =
      (‖scalarDim ℂ n‖ /
        √(‖scalarDim ℂ n‖ * (‖scalarDim ℂ j‖ * ‖scalarDim ℂ i‖ * ‖scalarDim ℂ m‖)) : ℝ) *
        daggerInner (β' ≫ α' ▷ m) (β ≫ α ▷ m) := by
  have h : α' ≫ dagger α = endScalar ℂ (α' ≫ dagger α) • 𝟙 k :=
    (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ k) _).symm
  change ((‖scalarDim ℂ k‖ / _ : ℝ) : ℂ) * endScalar ℂ (α' ≫ dagger α) *
    (((‖scalarDim ℂ n‖ / _ : ℝ) : ℂ) * endScalar ℂ (β' ≫ dagger β)) = _
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, mul_assoc ‖scalarDim ℂ k‖, weight_mul_weight
    (norm_scalarDim_pos k) (mul_pos (norm_scalarDim_pos j)
    (norm_scalarDim_pos i)), ← endScalar_comp_comp, ← id_whiskerRight,
    ← MonoidalLinear.smul_whiskerRight, ← h, daggerInner, dagger_comp,
    IsUnitaryFusion.dagger_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]

/-- The same for a diagram in which `i` and `m` come from one edge. -/
theorem inner_mul_inner_right {i j l m n : C} [Simple i] [Simple j] [Simple l] [Simple m] [Simple n]
    (γ γ' : l ⟶ i ⊗ m) (δ δ' : n ⟶ j ⊗ l) :
    (bulkSpinInner true l i m).inner γ γ' * (bulkSpinInner true n j l).inner δ δ' =
      (‖scalarDim ℂ n‖ /
        √(‖scalarDim ℂ n‖ * (‖scalarDim ℂ j‖ * ‖scalarDim ℂ i‖ * ‖scalarDim ℂ m‖)) : ℝ) *
        daggerInner (δ' ≫ j ◁ γ') (δ ≫ j ◁ γ) := by
  have h : γ' ≫ dagger γ = endScalar ℂ (γ' ≫ dagger γ) • 𝟙 l :=
    (endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ l) _).symm
  change ((‖scalarDim ℂ l‖ / _ : ℝ) : ℂ) * endScalar ℂ (γ' ≫ dagger γ) *
    (((‖scalarDim ℂ n‖ / _ : ℝ) : ℂ) * endScalar ℂ (δ' ≫ dagger δ)) = _
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, mul_assoc ‖scalarDim ℂ l‖,
    mul_right_comm ‖scalarDim ℂ n‖, weight_mul_weight
    (norm_scalarDim_pos l) (mul_pos (norm_scalarDim_pos i)
    (norm_scalarDim_pos m)), ← endScalar_comp_comp, ← MonoidalCategory.whiskerLeft_id,
    ← MonoidalLinear.whiskerLeft_smul, ← h, daggerInner, dagger_comp,
    IsUnitaryFusion.dagger_whiskerLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, mul_comm (_ * _) ‖scalarDim ℂ j‖, ← mul_assoc ‖scalarDim ℂ j‖]

section FMove

variable [Fintype (SimpleClass C)] (j i m n : C) [Simple j] [Simple i] [Simple m] [Simple n]

/-- The diagrams in which the edges `j` and `i` come from one edge, with any label. -/
abbrev LeftTrees : Type _ :=
  ∀ k : SimpleClass C, (k.out ⟶ j ⊗ i) ⊗[ℂ] (n ⟶ k.out ⊗ m)

/-- The diagrams in which the edges `i` and `m` come from one edge, with any label. -/
abbrev RightTrees : Type _ :=
  ∀ l : SimpleClass C, (l.out ⟶ i ⊗ m) ⊗[ℂ] (n ⟶ j ⊗ l.out)

/-- A diagram of the first kind with the label `k`. -/
def treeLeft (k : SimpleClass C) : (k.out ⟶ j ⊗ i) ⊗[ℂ] (n ⟶ k.out ⊗ m) →ₗ[ℂ] (n ⟶ (j ⊗ i) ⊗ m) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun α β => β ≫ α ▷ m)
    (by simp) (by simp) (by simp) (by simp))

/-- A diagram of the second kind with the label `l`. -/
def treeRight (l : SimpleClass C) : (l.out ⟶ i ⊗ m) ⊗[ℂ] (n ⟶ j ⊗ l.out) →ₗ[ℂ] (n ⟶ j ⊗ (i ⊗ m)) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun γ δ => δ ≫ j ◁ γ)
    (by simp) (by simp) (by simp) (by simp))

/-- The inner product of the diagrams of the first kind. -/
@[reducible]
def leftTreesInner : InnerProductSpace.Core ℂ (LeftTrees j i m n) :=
  .pi fun k => .tensor (bulkSpinInner true k.out j i) (bulkSpinInner true n k.out m)

/-- The inner product of the diagrams of the second kind. -/
@[reducible]
def rightTreesInner : InnerProductSpace.Core ℂ (RightTrees j i m n) :=
  .pi fun l => .tensor (bulkSpinInner true l.out i m) (bulkSpinInner true n j l.out)

/-- The `F`-move is unitary: two pairs of diagrams with the same morphisms have the same inner
product. -/
theorem associator_unitary (x x' : LeftTrees j i m n) (y y' : RightTrees j i m n)
    (h : (∑ k, treeLeft j i m n k (x k)) ≫ (α_ j i m).hom = ∑ l, treeRight j i m n l (y l))
    (h' : (∑ k, treeLeft j i m n k (x' k)) ≫ (α_ j i m).hom = ∑ l, treeRight j i m n l (y' l)) :
    (leftTreesInner j i m n).inner x x' = (rightTreesInner j i m n).inner y y' := by
  have hne {k l : SimpleClass C} (hkl : k ≠ l) {X : C} (f : k.out ⟶ X) (g : X ⟶ l.out) :
      f ≫ g = 0 := SimpleClass.hom_out_eq_zero_of_ne hkl _
  refine (inner_eq_of_tmul (e := treeLeft j i m n)
    (fun k α α' β β' => inner_mul_inner_left α α' β β') (fun k l hkl α β γ δ => ?_) x x').trans
    (Eq.trans ?_ (inner_eq_of_tmul (e := treeRight j i m n)
      (fun l γ γ' δ δ' => inner_mul_inner_right γ γ' δ δ') (fun k l hkl α β γ δ => ?_) y y').symm)
  · change endScalar ℂ ((β ≫ α ▷ m) ≫ dagger (δ ≫ γ ▷ m)) = 0
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc,
      hne hkl]
    simp [endScalar_zero]
  · rw [← h, ← h', daggerInner_comp_left, Category.assoc, IsUnitaryFusion.dagger_associator,
      Iso.hom_inv_id, Category.comp_id]
  · change endScalar ℂ ((β ≫ j ◁ α) ≫ dagger (δ ≫ j ◁ γ)) = 0
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hne hkl]
    simp [endScalar_zero]

end FMove

end BulkSpin

/-! ### Spins at the boundary -/

section BoundarySpin

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

/-- The quantum dimensions of all objects of the module category are those of a trace on it. -/
theorem boundaryDim_trace [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsModuleCategory ℂ C M]
    [IsSemisimple M] [Finite (SimpleClass M)] (hdim : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out)
    (hM : IsIndecomposableModuleCategory C M) (Θ : ModuleTrace ℂ C M)
    (hΘ : ∀ m : SimpleClass M, 0 < Θ.tr m.out (𝟙 m.out)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : M, Θ.tr m (𝟙 m) = (c * boundaryDim C m : ℝ) :=
  exists_tr_eq_mul_sqrt hdim hM hΘ

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] in
/-- The trace of an endomorphism of a simple object of the module category. -/
theorem tr_simple [IsLocallyFinite ℂ M] (Θ : ModuleTrace ℂ C M) {m : M} [Simple m] (f : m ⟶ m) :
    Θ.tr m f = Θ.tr m (𝟙 m) * endScalar ℂ f := by
  conv_lhs => rw [← endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ m) f]
  rw [map_smul, smul_eq_mul, mul_comm]

variable [DaggerCategory C] [IsCStarFusion C] [DaggerCategory M] [hM : IsCStarModuleCategory C M]

section Formula

variable {x : C} {m n : M} [Simple x] [Simple m] [Simple n]

/-- The formula of the source at a boundary vertex whose bulk edge leaves it, for a trace on the
module category that gives the boundary label its quantum dimension. -/
theorem boundarySpinInner_eq_trace (Θ : ModuleTrace ℂ C M) (hΘ : Θ.tr m (𝟙 m) = boundaryDim C m)
    (ξ η : m ⟶ x ⊙ₗ n) :
    (boundarySpinInner true x m n).inner ξ η = Θ.tr (x ⊙ₗ n) (dagger ξ ≫ η) /
      (√(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) : ℝ) := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  change ((boundaryDim C m / _ : ℝ) : ℂ) * endScalar ℂ (η ≫ dagger ξ) = _
  rw [Θ.tr_comm, tr_simple, hΘ, Complex.ofReal_div]
  ring

/-- The formula of the source at a boundary vertex whose bulk edge comes in. -/
theorem boundarySpinInner_merge_eq_trace (Θ : ModuleTrace ℂ C M)
    (hΘ : Θ.tr n (𝟙 n) = boundaryDim C n) (ξ η : x ⊙ₗ m ⟶ n) :
    (boundarySpinInner false x m n).inner ξ η = Θ.tr n (dagger ξ ≫ η) /
      (√(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) : ℝ) := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  change ((boundaryDim C n / _ : ℝ) : ℂ) * endScalar ℂ (dagger ξ ≫ dagger (dagger η)) = _
  rw [dagger_dagger, tr_simple, hΘ, Complex.ofReal_div]
  ring

/-- A boundary vertex whose bulk edge has the unit label is a unit vector. -/
theorem boundarySpinInner_actionUnitIso [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [Simple (𝟙_ C)] :
    (boundarySpinInner true (𝟙_ C) m m).inner (λₗ[C] m).inv (λₗ[C] m).inv = 1 := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  change ((boundaryDim C m / √(‖scalarDim ℂ (𝟙_ C)‖ * boundaryDim C m * boundaryDim C m) : ℝ) : ℂ) *
    endScalar ℂ ((λₗ[C] m).inv ≫ dagger (λₗ[C] m).inv) = 1
  have h : dagger (λₗ[C] m).inv = (λₗ[C] m).hom := by
    rw [← hM.dagger_actionUnitIso, dagger_dagger]
  have h1 : scalarDim ℂ (𝟙_ C) = 1 := PivotalCategoryB.scalarDim_unit ℂ IsFusion.unit_end
  have h2 := boundaryDim_pos (C := C) m
  rw [h, Iso.inv_hom_id, endScalar_id ℂ (id_nonzero m), h1, norm_one, one_mul, mul_one,
    Real.sqrt_mul_self h2.le, div_self h2.ne', Complex.ofReal_one]

/-- The spins of a boundary vertex whose bulk edge has the unit label have an orthonormal basis with
one member when the boundary labels agree and none otherwise. -/
theorem exists_basis_boundarySpin_unit [Simple (𝟙_ C)] (split : Bool) :
    ∃ b : Module.Basis (PLift (Nonempty (m ≅ n))) ℂ (boundarySpin ℂ split (𝟙_ C) m n),
      IsOrthonormal (boundarySpinInner split (𝟙_ C) m n) b := by
  classical
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  have := IsLocallyFinite.hasKernels ℂ M
  have (X Y : M) : FiniteDimensional ℂ (X ⟶ Y) := IsLocallyFinite.finite_hom X Y
  refine exists_isOrthonormal _ (Eq.trans ?_ (finrank_hom_simple_simple ℂ m n))
  cases split
  · exact (Linear.homCongr ℂ (λₗ[C] m) (Iso.refl n)).finrank_eq
  · exact (Linear.homCongr ℂ (Iso.refl m) (λₗ[C] n)).finrank_eq

end Formula

section FMove

variable {i j k l : C} {m n : M} [Simple i] [Simple j] [Simple k] [Simple m] [Simple n]

/-- The inner products of the two vertices of a diagram in which the bulk edges `j` and `i` come
from one edge that leaves the boundary, in terms of its morphism. -/
theorem inner_mul_inner_bulk (α α' : k ⟶ j ⊗ i) (β β' : n ⟶ k ⊙ₗ m) :
    (bulkSpinInner true k j i).inner α α' * (boundarySpinInner true k n m).inner β β' =
      (boundaryDim C n /
        √(boundaryDim C n * (‖scalarDim ℂ j‖ * ‖scalarDim ℂ i‖ * boundaryDim C m)) : ℝ) *
        daggerInner (β' ≫ α' ⊵ₗ m) (β ≫ α ⊵ₗ m) := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  have h : (α' ≫ dagger α) ⊵ₗ m = endScalar ℂ (α' ≫ dagger α) • 𝟙 (k ⊙ₗ m) := by
    conv_lhs => rw [← endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ k)
      (α' ≫ dagger α), ActionLinear.smul_actionHomLeft, id_actionHomLeft]
  change ((‖scalarDim ℂ k‖ / _ : ℝ) : ℂ) * endScalar ℂ (α' ≫ dagger α) *
    (((boundaryDim C n / √(‖scalarDim ℂ k‖ * boundaryDim C n * boundaryDim C m) : ℝ) : ℂ) *
      endScalar ℂ (β' ≫ dagger β)) = _
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, mul_assoc ‖scalarDim ℂ k‖,
    mul_comm ‖scalarDim ℂ k‖ (boundaryDim C n), weight_mul_weight (norm_scalarDim_pos k)
      (mul_pos (norm_scalarDim_pos j) (norm_scalarDim_pos i)),
    ← endScalar_comp_comp, ← h, daggerInner, dagger_comp,
    IsUnitaryModuleCategory.dagger_actionHomLeft, comp_actionHomLeft, Category.assoc,
    Category.assoc]

/-- The same for a diagram in which `j` and `i` leave the boundary one after the other. -/
theorem inner_mul_inner_boundary {l : M} [Simple l] (γ γ' : l ⟶ i ⊙ₗ m) (δ δ' : n ⟶ j ⊙ₗ l) :
    (boundarySpinInner true i l m).inner γ γ' * (boundarySpinInner true j n l).inner δ δ' =
      (boundaryDim C n /
        √(boundaryDim C n * (‖scalarDim ℂ j‖ * ‖scalarDim ℂ i‖ * boundaryDim C m)) : ℝ) *
        daggerInner (δ' ≫ j ⊴ₗ γ') (δ ≫ j ⊴ₗ γ) := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  have h : j ⊴ₗ (γ' ≫ dagger γ) = endScalar ℂ (γ' ≫ dagger γ) • 𝟙 (j ⊙ₗ l) := by
    conv_lhs => rw [← endScalar_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end ℂ l)
      (γ' ≫ dagger γ), ActionLinear.actionHomRight_smul, actionHomRight_id]
  have hl := boundaryDim_pos (C := C) l
  have hw : boundaryDim C l / √(‖scalarDim ℂ i‖ * boundaryDim C l * boundaryDim C m) *
      (boundaryDim C n / √(‖scalarDim ℂ j‖ * boundaryDim C n * boundaryDim C l)) =
        boundaryDim C n /
          √(boundaryDim C n * (‖scalarDim ℂ j‖ * ‖scalarDim ℂ i‖ * boundaryDim C m)) := by
    have := weight_mul_weight (n := boundaryDim C n) (q := ‖scalarDim ℂ j‖) hl
      (mul_pos (norm_scalarDim_pos i) (boundaryDim_pos (C := C) m))
    convert this using 4 <;> ring
  change ((boundaryDim C l / _ : ℝ) : ℂ) * endScalar ℂ (γ' ≫ dagger γ) *
    (((boundaryDim C n / _ : ℝ) : ℂ) * endScalar ℂ (δ' ≫ dagger δ)) = _
  rw [mul_mul_mul_comm, ← Complex.ofReal_mul, hw, ← endScalar_comp_comp, ← h, daggerInner,
    dagger_comp, IsUnitaryModuleCategory.dagger_actionHomRight, actionHomRight_comp, Category.assoc,
    Category.assoc]

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

variable (C i j m n) in
/-- The diagrams in which the bulk edges `j` and `i` come from one edge that leaves the boundary,
with any label. -/
abbrev BulkTrees : Type _ :=
  ∀ k : SimpleClass C, (k.out ⟶ j ⊗ i) ⊗[ℂ] (n ⟶ k.out ⊙ₗ m)

variable (i j m n) in
/-- The diagrams in which the bulk edges `j` and `i` leave the boundary one after the other, with
any label between them. -/
abbrev BoundaryTrees : Type _ :=
  ∀ l : SimpleClass M, (l.out ⟶ i ⊙ₗ m) ⊗[ℂ] (n ⟶ j ⊙ₗ l.out)

variable (C i j m n) in
/-- The morphism of a diagram of the first kind with the label `k`. -/
def bulkTree (k : SimpleClass C) :
    (k.out ⟶ j ⊗ i) ⊗[ℂ] (n ⟶ k.out ⊙ₗ m) →ₗ[ℂ] (n ⟶ (j ⊗ i) ⊙ₗ m) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun α β => β ≫ α ⊵ₗ m)
    (by simp [ActionLinear.add_actionHomLeft (k := ℂ)])
    (by simp [ActionLinear.smul_actionHomLeft]) (by simp) (by simp))

variable (i j m n) in
/-- The morphism of a diagram of the second kind with the label `l`. -/
def boundaryTree (l : SimpleClass M) :
    (l.out ⟶ i ⊙ₗ m) ⊗[ℂ] (n ⟶ j ⊙ₗ l.out) →ₗ[ℂ] (n ⟶ j ⊙ₗ i ⊙ₗ m) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun γ δ => δ ≫ j ⊴ₗ γ)
    (by simp [ActionLinear.actionHomRight_add (k := ℂ)])
    (by simp [ActionLinear.actionHomRight_smul]) (by simp) (by simp))

variable (C i j m n) in
/-- The inner product of the diagrams of the first kind. -/
@[reducible]
def bulkTreesInner : InnerProductSpace.Core ℂ (BulkTrees C i j m n) :=
  .pi fun k => .tensor (bulkSpinInner true k.out j i) (boundarySpinInner true k.out n m)

variable (i j m n) in
/-- The inner product of the diagrams of the second kind. -/
@[reducible]
def boundaryTreesInner : InnerProductSpace.Core ℂ (BoundaryTrees i j m n) :=
  .pi fun l => .tensor (boundarySpinInner true i l.out m) (boundarySpinInner true j n l.out)

/-- The `F`-move at the boundary is unitary: two pairs of diagrams with the same morphisms have the
same inner product. -/
theorem actionAssocIso_unitary {x x' : BulkTrees C i j m n} {y y' : BoundaryTrees i j m n}
    (h : (∑ k, bulkTree C i j m n k (x k)) ≫ (αₗ j i m).hom = ∑ l, boundaryTree i j m n l (y l))
    (h' : (∑ k, bulkTree C i j m n k (x' k)) ≫ (αₗ j i m).hom =
      ∑ l, boundaryTree i j m n l (y' l)) :
    (bulkTreesInner C i j m n).inner x x' = (boundaryTreesInner i j m n).inner y y' := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  refine (inner_eq_of_tmul (e := bulkTree C i j m n)
    (fun k α α' β β' => inner_mul_inner_bulk α α' β β') (fun k l hkl α β γ δ => ?_) x x').trans
    (Eq.trans ?_ (inner_eq_of_tmul (e := boundaryTree i j m n)
      (fun l γ γ' δ δ' => inner_mul_inner_boundary γ γ' δ δ')
      (fun k l hkl α β γ δ => ?_) y y').symm)
  · change endScalar ℂ ((β ≫ α ⊵ₗ m) ≫ dagger (δ ≫ γ ⊵ₗ m)) = 0
    rw [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomLeft, Category.assoc,
      ← comp_actionHomLeft_assoc, SimpleClass.hom_out_eq_zero_of_ne hkl (α ≫ dagger γ),
      ActionLinear.zero_actionHomLeft ℂ]
    simp [endScalar_zero]
  · rw [← h, ← h', daggerInner_comp_left, Category.assoc, hM.dagger_actionAssocIso,
      Iso.hom_inv_id, Category.comp_id]
  · change endScalar ℂ ((β ≫ j ⊴ₗ α) ≫ dagger (δ ≫ j ⊴ₗ γ)) = 0
    rw [dagger_comp, IsUnitaryModuleCategory.dagger_actionHomRight, Category.assoc,
      ← actionHomRight_comp_assoc, SimpleClass.hom_out_eq_zero_of_ne hkl (α ≫ dagger γ),
      ActionLinear.actionHomRight_zero ℂ]
    simp [endScalar_zero]

end FMove

end BoundarySpin

/-! ### The boundary with the labels of the bulk -/

section Regular

attribute [local instance] MonoidalCategory.selfLeftAction isCStarModuleCategory_self

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]

/-- When `C` acts on itself every object has its quantum dimension in the bulk. -/
theorem boundaryDim_self (hdim : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out) (x : C) :
    boundaryDim C x = ‖scalarDim ℂ x‖ :=
  (congrArg Real.sqrt (sum_dim_end_self hdim x)).trans (Real.sqrt_sq (norm_nonneg _))

variable [DaggerCategory C] [IsCStarFusion C] (hdim : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out)
  {x m n : C} [Simple x] [Simple m] [Simple n]

include hdim

/-- At the boundary with the labels of the bulk a vertex whose bulk edge leaves it is a vertex of
the bulk that splits. -/
theorem boundarySpinInner_self (ξ η : m ⟶ x ⊗ n) :
    (boundarySpinInner (M := C) true x m n).inner ξ η = (bulkSpinInner true m x n).inner ξ η := by
  change ((boundaryDim C m / √(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) : ℝ) : ℂ) *
      endScalar ℂ (η ≫ dagger ξ) = ((‖scalarDim ℂ m‖ / _ : ℝ) : ℂ) * endScalar ℂ (η ≫ dagger ξ)
  rw [boundaryDim_self hdim, boundaryDim_self hdim, mul_comm ‖scalarDim ℂ x‖]

/-- A boundary vertex whose bulk edge comes in is a vertex of the bulk that merges. -/
theorem boundarySpinInner_merge_self (ξ η : x ⊗ m ⟶ n) :
    (boundarySpinInner (M := C) false x m n).inner ξ η = (bulkSpinInner false n x m).inner ξ η := by
  change ((boundaryDim C n / √(‖scalarDim ℂ x‖ * boundaryDim C m * boundaryDim C n) : ℝ) : ℂ) *
      endScalar ℂ (dagger ξ ≫ dagger (dagger η)) =
    ((‖scalarDim ℂ n‖ / _ : ℝ) : ℂ) * endScalar ℂ (dagger ξ ≫ dagger (dagger η))
  rw [boundaryDim_self hdim, boundaryDim_self hdim, mul_comm (_ * _) ‖scalarDim ℂ n‖, mul_assoc]

end Regular

/-! ### The space -/

section Space

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} {L : SurfaceLattice V W E}

/-- A product of vectors of all edges and vertices. -/
def pureState (xE : E → SimpleClass C → k) (xW : W → SimpleClass M → k)
    (xV : ∀ v, L.BulkSite k C v) (xB : ∀ w, L.BoundarySite k C M w) : L.Space k C M :=
  (PiTensorProduct.tprod k xE ⊗ₜ PiTensorProduct.tprod k xW) ⊗ₜ
    (PiTensorProduct.tprod k xV ⊗ₜ PiTensorProduct.tprod k xB)

/-- An operator made of operators on the edges and vertices acts on every factor. -/
theorem siteMap_pureState (fE : E → Module.End k (SimpleClass C → k))
    (fW : W → Module.End k (SimpleClass M → k)) (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) (xE : E → SimpleClass C → k)
    (xW : W → SimpleClass M → k) (xV : ∀ v, L.BulkSite k C v) (xB : ∀ w, L.BoundarySite k C M w) :
    L.siteMap k C M fE fW fV fB (pureState xE xW xV xB) =
      pureState (fun e => fE e (xE e)) (fun w => fW w (xW w)) (fun v => fV v (xV v))
        fun w => fB w (xB w) :=
  congrArg₂ (· ⊗ₜ ·) (congrArg₂ (· ⊗ₜ ·) (PiTensorProduct.map_tprod _ _)
    (PiTensorProduct.map_tprod _ _)) (congrArg₂ (· ⊗ₜ ·) (PiTensorProduct.map_tprod _ _)
    (PiTensorProduct.map_tprod _ _))

/-- Linear maps that agree on the products are equal: the products span the space. -/
theorem hom_ext_pureState {Q : Type*} [AddCommGroup Q] [Module k Q] {f g : L.Space k C M →ₗ[k] Q}
    (h : ∀ xE xW xV xB, f (pureState xE xW xV xB) = g (pureState xE xW xV xB)) : f = g :=
  TensorProduct.ext (TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun xE =>
    PiTensorProduct.ext (MultilinearMap.ext fun xW => TensorProduct.ext (PiTensorProduct.ext
      (MultilinearMap.ext fun xV => PiTensorProduct.ext (MultilinearMap.ext fun xB =>
        h xE xW xV xB)))))))

open Classical in
/-- The operator that changes a label changes this label and kills every other one. -/
theorem relabel_single {I : Type*} (y y' z : I) :
    relabel k y y' (Pi.single z 1) = if z = y then Pi.single y' 1 else 0 := by
  change (Pi.single y' ((Pi.single z 1 : I → k) y) : I → k) = _
  rw [Pi.single_apply, apply_ite (Pi.single y'), Pi.single_zero]
  exact if_congr eq_comm rfl rfl

end Space

section Hilbert

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [DaggerCategory M] [hM : IsCStarModuleCategory C M] {V W E : Type*} [Fintype V] [Fintype W]
  [Fintype E] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] {L : SurfaceLattice V W E}

/-- The inner product of two products of vectors of all edges and vertices. -/
theorem inner_pureState (xE yE : E → SimpleClass C → ℂ) (xW yW : W → SimpleClass M → ℂ)
    (xV yV : ∀ v, L.BulkSite ℂ C v) (xB yB : ∀ w, L.BoundarySite ℂ C M w) :
    inner ℂ (pureState (L := L) xE xW xV xB) (pureState yE yW yV yB) =
      ((∏ e, ∑ i, yE e i * conj (xE e i)) * ∏ w, ∑ i, yW w i * conj (xW w i)) *
        ((∏ v, ∑ t, (bulkSpinInner (L.split v) (t 0).out (t 1).out (t 2).out).inner (xV v t)
          (yV v t)) *
        ∏ w, ∑ t, (boundarySpinInner (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out).inner
          (xB w t) (yB w t)) := by
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  have hC := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have hM : Finite (SimpleClass M) := inferInstance
  obtain rfl := Subsingleton.elim ‹Fintype V› (Fintype.ofFinite V)
  obtain rfl := Subsingleton.elim ‹Fintype W› (Fintype.ofFinite W)
  obtain rfl := Subsingleton.elim ‹Fintype E› (Fintype.ofFinite E)
  obtain rfl := Subsingleton.elim ‹Fintype (SimpleClass C)› (@Fintype.ofFinite _ hC)
  obtain rfl := Subsingleton.elim ‹Fintype (SimpleClass M)› (@Fintype.ofFinite _ hM)
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite E
  exact (InnerProductSpace.Core.tensor_tmul _ _ _ _ _ _).trans (congrArg₂ (· * ·)
    ((InnerProductSpace.Core.tensor_tmul _ _ _ _ _ _).trans (congrArg₂ (· * ·)
      (InnerProductSpace.Core.piTensor_tprod _ _ _) (InnerProductSpace.Core.piTensor_tprod _ _ _)))
    ((InnerProductSpace.Core.tensor_tmul _ _ _ _ _ _).trans (congrArg₂ (· * ·)
      (InnerProductSpace.Core.piTensor_tprod _ _ _) (InnerProductSpace.Core.piTensor_tprod _ _ _))))

omit [Fintype V] [Fintype W] [Fintype E] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
/-- An inner product is determined by its values at the products. -/
theorem spaceInner_unique {c : InnerProductSpace.Core ℂ (L.Space ℂ C M)}
    (h : ∀ xE xW xV xB yE yW yV yB, c.inner (pureState xE xW xV xB) (pureState yE yW yV yB) =
      inner ℂ (pureState (L := L) (M := M) xE xW xV xB) (pureState yE yW yV yB)) :
    c = L.spaceInner := by
  refine InnerProductSpace.Core.eq_of_inner fun x y => ?_
  have hl (c : InnerProductSpace.Core ℂ (L.Space ℂ C M)) (x) : ∃ f : L.Space ℂ C M →ₗ[ℂ] ℂ,
      ∀ y, f y = c.inner x y :=
    ⟨{ toFun := c.inner x
       map_add' := c.inner_add_right' x
       map_smul' := fun r y => c.inner_smul_right' x y r }, fun _ => rfl⟩
  have key (x) (hx : ∀ yE yW yV yB, c.inner x (pureState yE yW yV yB) =
      L.spaceInner.inner x (pureState yE yW yV yB)) (y) : c.inner x y = L.spaceInner.inner x y := by
    obtain ⟨f, hf⟩ := hl c x
    obtain ⟨g, hg⟩ := hl L.spaceInner x
    rw [← hf, ← hg, hom_ext_pureState (f := f) (g := g) fun yE yW yV yB => by rw [hf, hg, hx]]
  refine key x (fun yE yW yV yB => ?_) y
  rw [← c.conj_inner_symm, ← L.spaceInner.conj_inner_symm]
  exact congrArg conj (key _ (fun xE xW xV xB => h ..) x)

open Classical in
/-- The labels are orthonormal. -/
theorem sum_single_mul_single {I : Type*} [Fintype I] (a a' : I) :
    ∑ i, (Pi.single a' 1 : I → ℂ) i * conj ((Pi.single a 1 : I → ℂ) i) =
      if a = a' then 1 else 0 := by
  simp [Pi.single_apply]

open Classical in
/-- Orthonormal families of the factors are one of their sum. -/
theorem sum_inner_single {I : Type*} [Fintype I] [hI : DecidableEq I] {F : I → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] {c : ∀ i, InnerProductSpace.Core ℂ (F i)}
    {ι : I → Type*} {b : ∀ i, ι i → F i} (hb : ∀ i, IsOrthonormal (c i) (b i)) (x y : Σ i, ι i) :
    ∑ i, (c i).inner (@Pi.single I F _ hI x.1 (b _ x.2) i) (@Pi.single I F _ hI y.1 (b _ y.2) i) =
      if x = y then 1 else 0 := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  rw [Finset.sum_eq_single i (fun l _ hl => by
    rw [Pi.single_eq_of_ne hl, InnerProductSpace.Core.inner_zero_left'])
    fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]
  obtain rfl | hij := eq_or_ne i j
  · rw [Pi.single_eq_same, hb]
    exact if_congr (by simp) rfl rfl
  · rw [Pi.single_eq_of_ne hij, InnerProductSpace.Core.inner_zero_right', if_neg fun h =>
      hij (congrArg Sigma.fst h)]

variable (L) in
/-- The spins of a bulk vertex with the labels `t`. -/
abbrev BulkFiber (v : V) (t : Fin 3 → SimpleClass C) : Type _ :=
  bulkSpin ℂ (L.split v) (t 0).out (t 1).out (t 2).out

variable (L) in
/-- The spins of a boundary vertex with the labels `t`. -/
abbrev BoundaryFiber (w : W) (t : SimpleClass C × SimpleClass M × SimpleClass M) : Type _ :=
  boundarySpin ℂ (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out

variable (L) in
/-- A family of spins of a bulk vertex with the labels `t` is orthonormal. -/
abbrev BulkOrthonormal (v : V) (t : Fin 3 → SimpleClass C) {ι : Type*} (b : ι → BulkFiber L v t) :
    Prop :=
  IsOrthonormal (bulkSpinInner (L.split v) (t 0).out (t 1).out (t 2).out) b

variable (L) in
/-- A family of spins of a boundary vertex with the labels `t` is orthonormal. -/
abbrev BoundaryOrthonormal (w : W) (t : SimpleClass C × SimpleClass M × SimpleClass M) {κ : Type*}
    (d : κ → BoundaryFiber L w t) : Prop :=
  IsOrthonormal (boundarySpinInner (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out) d

/-- The labellings of the lattice: a label for every edge, and for every vertex three labels and one
of a family of morphisms. -/
abbrev Labelling (C : Type u) [Category.{v} C] [Preadditive C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] {V W : Type*} (E : Type*) (ι : V → (Fin 3 → SimpleClass C) → Type*)
    (κ : W → SimpleClass C × SimpleClass M × SimpleClass M → Type*) : Type _ :=
  (E → SimpleClass C) × (W → SimpleClass M) × (∀ v, Sigma (ι v)) × (∀ w, Sigma (κ w))

variable {ι : V → (Fin 3 → SimpleClass C) → Type*}
  {κ : W → SimpleClass C × SimpleClass M × SimpleClass M → Type*}

open Classical in
/-- The state of a labelling. -/
def labelledState (b : ∀ v t, ι v t → BulkFiber L v t) (d : ∀ w t, κ w t → BoundaryFiber L w t)
    (i : Labelling C M E ι κ) : L.Space ℂ C M :=
  pureState (fun e => Pi.single (i.1 e) 1) (fun w => Pi.single (i.2.1 w) 1)
    (fun v => Pi.single _ (b v _ (i.2.2.1 v).2)) fun w => Pi.single _ (d w _ (i.2.2.2 w).2)

open Classical in
/-- With orthonormal families of morphisms at the vertices the states of the labellings are
orthonormal. -/
theorem orthonormal_labelledState {b : ∀ v t, ι v t → BulkFiber L v t}
    {d : ∀ w t, κ w t → BoundaryFiber L w t} (hb : ∀ v t, BulkOrthonormal L v t (b v t))
    (hd : ∀ w t, BoundaryOrthonormal L w t (d w t)) : Orthonormal ℂ (labelledState b d) := by
  rw [orthonormal_iff_ite]
  rintro ⟨e, w, x, y⟩ ⟨e', w', x', y'⟩
  refine (inner_pureState ..).trans (Eq.trans (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => sum_single_mul_single (e i) (e' i))
      (Finset.prod_congr rfl fun i _ => sum_single_mul_single (w i) (w' i)))
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun v _ => sum_inner_single (hb v) (x v) (x' v))
      (Finset.prod_congr rfl fun i _ => sum_inner_single (hd i) (y i) (y' i)))) ?_)
  simp only [Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies,
    ite_zero_mul_ite_zero, mul_one, Prod.mk.injEq, funext_iff, and_assoc]

omit [RigidCategory C] [PivotalCategoryB C] in
/-- With bases of the morphisms at the vertices there are as many labellings as the dimension of the
space, so their states are a basis. -/
theorem card_labelling [∀ v t, Fintype (ι v t)] [∀ w t, Fintype (κ w t)] [DecidableEq V]
    [DecidableEq W] [DecidableEq E]
    (b : ∀ v t, Module.Basis (ι v t) ℂ (BulkFiber L v t))
    (d : ∀ w t, Module.Basis (κ w t) ℂ (BoundaryFiber L w t)) :
    Fintype.card (Labelling C M E ι κ) = Module.finrank ℂ (L.Space ℂ C M) := by
  have : IsLocallyFinite ℂ M := hM.toIsModuleCategory.toIsLocallyFinite
  rw [L.finrank_space]
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_sigma, Finset.prod_const,
    Finset.card_univ, Module.finrank_eq_card_basis (b _ _), Module.finrank_eq_card_basis (d _ _),
    mul_assoc]

end Hilbert

/-! ### Fibonacci labels -/

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion Fib.isCStarFusion Fib.simple_tau

/-- A vertex with three Fibonacci labels `τ`, whose dimension is the golden ratio `φ`: its morphism
can be an isometry, and then its square is `φ^{-1/2}`. -/
theorem bulkSpinInner_fib [RigidCategory (Fib complexDatum)] [PivotalCategoryB (Fib complexDatum)]
    (hτ : scalarDim ℂ (Fib.obj complexDatum 1) = (Real.goldenRatio : ℂ)) :
    ∃ ξ : Fib.obj complexDatum 1 ⟶ Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1,
      ξ ≫ dagger ξ = 𝟙 _ ∧ (bulkSpinInner true (Fib.obj complexDatum 1) (Fib.obj complexDatum 1)
        (Fib.obj complexDatum 1)).inner ξ ξ = (√Real.goldenRatio : ℂ)⁻¹ := by
  obtain ⟨f, hf⟩ : ∃ f : Fib.obj complexDatum 1 ⟶
      Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1, f ≠ 0 := by
    by_contra! h
    have : Subsingleton (Fib.obj complexDatum 1 ⟶
      Fib.obj complexDatum 1 ⊗ Fib.obj complexDatum 1) := ⟨fun f g => (h f).trans (h g).symm⟩
    exact FurtherTheorems.ForcedMeasurement.fib_fusionCoeff_tau Module.finrank_zero_of_subsingleton
  obtain ⟨c, -, hξ⟩ := exists_smul_isometry_of_ne_zero hf
  refine ⟨c • f, hξ, ?_⟩
  change ((‖scalarDim ℂ _‖ / √(‖scalarDim ℂ _‖ * ‖scalarDim ℂ _‖ * ‖scalarDim ℂ _‖) : ℝ) : ℂ) *
    endScalar ℂ ((c • f) ≫ dagger (c • f)) = _
  rw [hξ, endScalar_id ℂ (id_nonzero _), hτ, Complex.norm_real, Real.norm_of_nonneg
    Real.goldenRatio_pos.le, Real.sqrt_mul (mul_pos Real.goldenRatio_pos Real.goldenRatio_pos).le,
    Real.sqrt_mul_self Real.goldenRatio_pos.le, mul_one, div_mul_cancel_left₀
    Real.goldenRatio_pos.ne', Complex.ofReal_inv]

end Fibonacci

end StringNet.SurfaceSpaceSanity

end
