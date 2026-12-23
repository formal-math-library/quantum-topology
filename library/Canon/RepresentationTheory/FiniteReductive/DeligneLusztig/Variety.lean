import Canon.AlgebraicGeometry.EtaleCohomology.TraceFormula
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Induction
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# The Deligne–Lusztig variety and its quotient

Let `G = Spec H` be an affine algebraic group over a field `k` with an endomorphism `F` of `G(k)`, and
let `L` normalise `U`. The closed subscheme of `G` with the points `x` for which `x⁻¹ F(x) ∈ U` is the
Deligne–Lusztig variety `X`, and `Γ = G^F × (L^F)ᵒᵖ` acts on it by `x ↦ g x l`. The direct image of a
constant sheaf `Λ` along `π : X → X / Γ` is a sheaf of `Λ[Γ]`-modules, so that the cohomology of `X`
can be computed on `X / Γ` together with the action of `Γ`.

* `ComplementaryLemmas.EquivariantImage.sheaf`: the sheaf `π_* Λ` of `Λ[Γ]`-modules.
* `ComplementaryLemmas.DeligneLusztig.quotientMap`: the map `π : X ⟶ X / Γ`.
* `ComplementaryLemmas.DeligneLusztig.deck`: the action of `Γ` on `X` over `X / Γ`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite AlgebraicGeometry HopfAlgebra

namespace ComplementaryLemmas.EquivariantImage

variable {X Y : Scheme.{u}} (π : X ⟶ Y) {Γ : Type u} [Group Γ] (σ : Γ →* End (Over.mk π))
  (Λ : Type u) [CommRing Λ]

/-- For `f : V ⟶ W` étale over `Y`, the map `V ×_Y X ⟶ W ×_Y X`. -/
def baseChangeMap {V W : Y.Etale} (f : V ⟶ W) : pullback V.hom π ⟶ pullback W.hom π :=
  pullback.map _ _ _ _ f.left (𝟙 _) (𝟙 _) (by
    simpa only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id] using
      (MorphismProperty.Over.w f).symm)
    (by simp only [Functor.const_obj_obj, Category.comp_id, Category.id_comp])

/-- The action of `γ` on `V ×_Y X` through the second factor. -/
def act (V : Y.Etale) (γ : Γ) : pullback V.hom π ⟶ pullback V.hom π :=
  pullback.map _ _ _ _ (𝟙 _) (σ γ).left (𝟙 _)
    (by simp only [Functor.id_obj, Functor.const_obj_obj, Category.comp_id, Category.id_comp])
    ((Category.comp_id _).trans (Over.w (σ γ)).symm)

theorem act_one (V : Y.Etale) : act π σ V 1 = 𝟙 _ := by
  simp only [act, map_one]
  exact pullback.map_id

theorem act_mul (V : Y.Etale) (γ δ : Γ) : act π σ V (γ * δ) = act π σ V δ ≫ act π σ V γ := by
  simp only [act, map_mul]
  rw [pullback.map_comp]
  congr 1

theorem act_baseChangeMap {V W : Y.Etale} (f : V ⟶ W) (γ : Γ) :
    act π σ V γ ≫ baseChangeMap π f = baseChangeMap π f ≫ act π σ W γ := by
  simp only [act, baseChangeMap]
  rw [pullback.map_comp, pullback.map_comp]
  congr 1

theorem comap_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (s : LocallyConstant C Λ) :
    LocallyConstant.comapₗ Λ (f ≫ g).base.hom s =
      LocallyConstant.comapₗ Λ f.base.hom (LocallyConstant.comapₗ Λ g.base.hom s) := by
  ext x
  simp only [LocallyConstant.comapₗ_apply_apply, Scheme.Hom.comp_base, TopCat.hom_comp,
    ContinuousMap.comp_apply]

theorem comap_id {A : Scheme.{u}} (s : LocallyConstant A Λ) :
    LocallyConstant.comapₗ Λ (𝟙 A : A ⟶ A).base.hom s = s := by
  ext x
  simp only [LocallyConstant.comapₗ_apply_apply, Scheme.Hom.id_base, TopCat.hom_id,
    ContinuousMap.id_apply]

/-- The action of `Γ` on the locally constant functions on `V ×_Y X`. -/
def sections (V : Y.Etale) : Representation Λ Γ (LocallyConstant ↥(pullback V.hom π) Λ) where
  toFun γ := LocallyConstant.comapₗ Λ (act π σ V γ⁻¹).base.hom
  map_one' := LinearMap.ext fun s => by
    rw [inv_one, act_one, comap_id]
    rfl
  map_mul' γ δ := LinearMap.ext fun s => by
    rw [mul_inv_rev, act_mul, comap_comp]
    rfl

theorem baseChangeMap_id (V : Y.Etale) : baseChangeMap π (𝟙 V) = 𝟙 _ := by
  simp only [baseChangeMap]
  exact pullback.map_id

theorem baseChangeMap_comp {V W Z : Y.Etale} (f : V ⟶ W) (g : W ⟶ Z) :
    baseChangeMap π (f ≫ g) = baseChangeMap π f ≫ baseChangeMap π g := by
  simp only [baseChangeMap]
  rw [pullback.map_comp]
  congr 1

/-- The presheaf `V ↦ Λ^{V ×_Y X}`. -/
def presheaf : Y.Etaleᵒᵖ ⥤ Rep.{u} Λ Γ where
  obj V := Rep.of (sections π σ Λ V.unop)
  map {V W} f := Rep.ofHom
    { LocallyConstant.comapₗ Λ (baseChangeMap π f.unop).base.hom with
      isIntertwining' := fun γ => LinearMap.ext fun s => by
        have h := congrArg (fun m => LocallyConstant.comapₗ Λ m.base.hom s)
          (act_baseChangeMap π σ f.unop γ⁻¹)
        simp only [comap_comp] at h
        exact h.symm }
  map_id V := by
    ext s x
    exact LocallyConstant.congr_fun ((congrArg (fun m => LocallyConstant.comapₗ Λ m.base.hom s)
      (baseChangeMap_id π V.unop)).trans (comap_id Λ s)) x
  map_comp f g := by
    ext s x
    exact LocallyConstant.congr_fun ((congrArg (fun m => LocallyConstant.comapₗ Λ m.base.hom s)
      (baseChangeMap_comp π g.unop f.unop)).trans (comap_comp Λ _ _ s)) x

/-- The direct image `π_* Λ`, a sheaf of modules over `Λ[Γ]`. -/
def sheaf : Sheaf Y.smallEtaleTopology (ModuleCat.{u} (MonoidAlgebra Λ Γ)) :=
  (presheafToSheaf _ _).obj (presheaf π σ Λ ⋙ Rep.toModuleMonoidAlgebra)

end ComplementaryLemmas.EquivariantImage

namespace ComplementaryLemmas.DeligneLusztig

/-- `G^F × L^F` acts on the Deligne–Lusztig variety. -/
theorem mul_mem_variety {G : Type*} [Group G] (F : G →* G) {U L : Subgroup G}
    (hU : L ≤ Subgroup.normalizer (U : Set G)) {g x l : G} (hg : F g = g) (hl : F l = l) (hL : l ∈ L)
    (hx : x ∈ F.deligneLusztigVariety U) : g * x * l ∈ F.deligneLusztigVariety U := by
  have h := (Subgroup.mem_normalizer_iff''.1 (hU hL) (x⁻¹ * F x)).1 hx
  change (g * x * l)⁻¹ * F (g * x * l) ∈ U
  rw [map_mul, map_mul, hg, hl]
  simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h

/-- The finite group `G^F × (L^F)ᵒᵖ`. -/
abbrev ActingGroup {G : Type u} [Group G] (F : G →* G) (L : Subgroup G) : Type u :=
  F.eqLocus (MonoidHom.id G) × (L.subgroupOf (F.eqLocus (MonoidHom.id G)))ᵐᵒᵖ

/-- The representation `V` of `G^F × (L^F)ᵒᵖ` is a direct summand of a finite permutation module whose
stabilisers are those of points of the Deligne–Lusztig variety. -/
def IsPermutationSummand {G : Type u} [Group G] (F : G →* G) (U L : Subgroup G) {Λ : Type u}
    [CommRing Λ] (V : Rep.{u} Λ (ActingGroup F L)) : Prop :=
  ∃ (Ω : Type u) (_ : Finite Ω) (_ : MulAction (ActingGroup F L) Ω),
    (∀ ω : Ω, ∃ x ∈ F.deligneLusztigVariety U, ∀ γ : ActingGroup F L,
      γ • ω = ω ↔ (γ.1 : G) * x * (γ.2.unop : F.eqLocus (MonoidHom.id G)) = x) ∧
    Nonempty (Retract V (Rep.ofMulAction Λ (ActingGroup F L) Ω))

/-- The complex lies in finitely many degrees `≥ 0`, and its terms are direct summands of finite
permutation modules with stabilisers of points of the Deligne–Lusztig variety. -/
def IsPermutationComplex {G : Type u} [Group G] (F : G →* G) (U L : Subgroup G) {Λ : Type u}
    [CommRing Λ] (C : CochainComplex (Rep.{u} Λ (ActingGroup F L)) ℤ) : Prop :=
  (∃ n : ℕ, ∀ i : ℤ, (i < 0 ∨ (n : ℤ) < i) → IsZero (C.X i)) ∧
    ∀ i, IsPermutationSummand F U L (C.X i)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The translation `x ↦ g x l` of `G = Spec H`, on functions. -/
def translation (g l : Points k H k) : H →ₐ[k] H :=
  (pointsMap k H (Algebra.ofId k H) g * universalPoint k H *
    pointsMap k H (Algebra.ofId k H) l).val.ofConv

theorem pointsMap_universalPoint {R : Type*} [CommRing R] [Algebra k R] (x : Points k H R) :
    pointsMap k H x.val.ofConv (universalPoint k H) = x :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

theorem pointsMap_ofId {R : Type*} [CommRing R] [Algebra k R] (f : H →ₐ[k] R) (g : Points k H k) :
    pointsMap k H f (pointsMap k H (Algebra.ofId k H) g) = pointsMap k H (Algebra.ofId k R) g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => f.commutes _))

theorem comp_translation {R : Type*} [CommRing R] [Algebra k R] (g l : Points k H k)
    (x : Points k H R) : x.val.ofConv.comp (translation g l) =
      (pointsMap k H (Algebra.ofId k R) g * x * pointsMap k H (Algebra.ofId k R) l).val.ofConv := by
  change (pointsMap k H x.val.ofConv (pointsMap k H (Algebra.ofId k H) g * universalPoint k H *
    pointsMap k H (Algebra.ofId k H) l)).val.ofConv = _
  rw [map_mul, map_mul, pointsMap_universalPoint, pointsMap_ofId, pointsMap_ofId]

theorem translation_comp (g l g' l' : Points k H k) :
    (translation g' l').comp (translation g l) = translation (g * g') (l' * l) := by
  have h := comp_translation g l (pointsMap k H (Algebra.ofId k H) g' * universalPoint k H *
    pointsMap k H (Algebra.ofId k H) l')
  rw [translation, h, translation, map_mul, map_mul]
  simp only [mul_assoc]

theorem translation_one : translation (1 : Points k H k) 1 = AlgHom.id k H := by
  rw [translation, map_one, one_mul, mul_one]
  rfl

/-- The functions on `G` that vanish at the points of `Z`. -/
def vanishingIdeal (Z : Set (Points k H k)) : Ideal H :=
  ⨅ x ∈ Z, RingHom.ker x.val.ofConv

theorem mem_vanishingIdeal {Z : Set (Points k H k)} {a : H} :
    a ∈ vanishingIdeal Z ↔ ∀ x ∈ Z, x.val.ofConv a = 0 := by
  simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]

theorem apply_translation (x g l : Points k H k) (a : H) :
    x.val.ofConv (translation g l a) = (g * x * l).val.ofConv a := by
  have h := DFunLike.congr_fun (comp_translation g l x) a
  rw [show Algebra.ofId k k = AlgHom.id k k from rfl] at h
  exact h

section Action

variable (F : Points k H k →* Points k H k) {U L : Subgroup (Points k H k)}
  (hU : L ≤ Subgroup.normalizer (U : Set (Points k H k)))

/-- The coordinate ring of the Deligne–Lusztig variety of `U`. -/
abbrev VarietyRing (U : Subgroup (Points k H k)) : Type u :=
  H ⧸ vanishingIdeal (F.deligneLusztigVariety U)

/-- The element `(g, l)` acts on the Deligne–Lusztig variety by `x ↦ g x l`; here on functions. -/
def varietyAct (γ : ActingGroup F L) : VarietyRing F U →ₐ[k] VarietyRing F U :=
  Ideal.quotientMapₐ _ (translation γ.1.1 γ.2.unop.1.1) fun a ha => by
    rw [Ideal.mem_comap, mem_vanishingIdeal]
    intro x hx
    exact (apply_translation _ _ _ _).trans (mem_vanishingIdeal.1 ha _
      (mul_mem_variety F hU γ.1.2 γ.2.unop.1.2 γ.2.unop.2 hx))

theorem varietyAct_mk (γ : ActingGroup F L) (a : H) :
    varietyAct F hU γ (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (translation γ.1.1 γ.2.unop.1.1 a) := rfl

theorem varietyAct_one : varietyAct F hU 1 = AlgHom.id k _ :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a =>
    congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun translation_one a))

theorem varietyAct_mul (γ δ : ActingGroup F L) :
    varietyAct F hU (γ * δ) = (varietyAct F hU δ).comp (varietyAct F hU γ) :=
  Ideal.Quotient.algHom_ext _ (AlgHom.ext fun a =>
    congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun (translation_comp γ.1.1 γ.2.unop.1.1
      δ.1.1 δ.2.unop.1.1) a).symm)

/-- The functions on the quotient of the Deligne–Lusztig variety by `G^F × L^F`. -/
def quotientRing : Subalgebra k (VarietyRing F U) :=
  ⨅ γ, AlgHom.equalizer (varietyAct F hU γ) (AlgHom.id k _)

/-- The quotient map of the Deligne–Lusztig variety by `G^F × L^F`. -/
def quotientMap : Spec (.of (VarietyRing F U)) ⟶ Spec (.of (quotientRing F hU)) :=
  Spec.map (CommRingCat.ofHom (quotientRing F hU).val.toRingHom)

theorem varietyAct_apply_of_mem (γ : ActingGroup F L) {a : VarietyRing F U}
    (ha : a ∈ quotientRing F hU) : varietyAct F hU γ a = a :=
  Algebra.mem_iInf.1 ha γ

/-- The action of `G^F × L^F` on the Deligne–Lusztig variety, over the quotient. -/
def deck : ActingGroup F L →* End (Over.mk (quotientMap F hU)) where
  toFun γ := Over.homMk (Spec.map (CommRingCat.ofHom (varietyAct F hU γ).toRingHom)) <| by
    simp only [Over.mk_left, Over.mk_hom, quotientMap]
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact varietyAct_apply_of_mem F hU γ a.2
  map_one' := Over.OverMorphism.ext <| by
    simp only [Over.homMk_left, varietyAct_one]
    exact Spec.map_id _
  map_mul' γ δ := Over.OverMorphism.ext <| by
    simp only [Over.homMk_left, varietyAct_mul]
    exact Spec.map_comp (CommRingCat.ofHom (varietyAct F hU γ).toRingHom)
      (CommRingCat.ofHom (varietyAct F hU δ).toRingHom)

end Action

/-- Presheaves extend by zero along an open immersion. -/
theorem hasLeftKanExtension_of_isOpenImmersion {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    {A : Type w} [Category.{v} A] [HasInitial A] (P : U.Etaleᵒᵖ ⥤ A) :
    j.etaleCompose.op.HasLeftKanExtension P := by
  have h (V : X.Etaleᵒᵖ) : HasColimit (CostructuredArrow.proj j.etaleCompose.op V ⋙ P) := by
    obtain hV | ⟨⟨c⟩⟩ := isEmpty_or_nonempty (CostructuredArrow j.etaleCompose.op V)
    · have := hasColimitsOfShape_of_equivalence (C := A) (equivalenceOfIsEmpty (Discrete PEmpty.{1})
        (CostructuredArrow j.etaleCompose.op V))
      infer_instance
    · have hc (d : CostructuredArrow j.etaleCompose.op V) :
          (d.hom.unop.left ≫ d.left.unop.hom) ≫ j = V.unop.hom :=
        (Category.assoc _ _ _).trans (MorphismProperty.Over.w d.hom.unop)
      have : Etale (c.hom.unop.left ≫ c.left.unop.hom) :=
        MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ j inferInstance
          (by rw [hc]; exact V.unop.prop)
      let W : U.Etale := MorphismProperty.Over.mk ⊤ (c.hom.unop.left ≫ c.left.unop.hom) this
      let i : V.unop ⟶ j.etaleCompose.obj W :=
        MorphismProperty.Over.homMk (𝟙 _) ((Category.id_comp _).trans (hc c))
      let m (d : CostructuredArrow j.etaleCompose.op V) : W ⟶ d.left.unop :=
        MorphismProperty.Over.homMk d.hom.unop.left ((cancel_mono j).1 ((hc d).trans (hc c).symm))
      have hT : IsTerminal (CostructuredArrow.mk (Y := op W) i.op) := IsTerminal.ofUniqueHom
        (fun d => CostructuredArrow.homMk (m d).op (Quiver.Hom.unop_inj
          (MorphismProperty.Over.Hom.ext (Category.id_comp _))))
        (fun d f => CostructuredArrow.hom_ext _ _ (Quiver.Hom.unop_inj
          (MorphismProperty.Over.Hom.ext ((Category.id_comp _).symm.trans
            (congrArg (fun q => q.unop.left) (CostructuredArrow.w f))))))
      exact ⟨⟨_, colimitOfDiagramTerminal hT _⟩⟩
  have : Functor.HasPointwiseLeftKanExtension j.etaleCompose.op P := h
  infer_instance

/-- A complex of representations as a complex of modules over the group ring. -/
def toModules {Λ Γ : Type u} [CommRing Λ] [Group Γ] (C : CochainComplex (Rep.{u} Λ Γ) ℤ) :
    CochainComplex (ModuleCat.{u} (MonoidAlgebra Λ Γ)) ℤ :=
  ((Rep.toModuleMonoidAlgebra.{u} (k := Λ) (G := Γ)).mapHomologicalComplex (.up ℤ)).obj C

attribute [local instance] hasLeftKanExtension_of_isOpenImmersion in
/-- The complex `C` of representations of `Γ = G^F × (L^F)ᵒᵖ` is quasi-isomorphic, as a complex of
`Λ[Γ]`-modules, to `RΓ_c(X, Λ) = RΓ_c(X / Γ, π_* Λ)` for the Deligne–Lusztig variety `X` with the
quotient map `π : X ⟶ X / Γ`: for some completion of `X / Γ` over `k` and some injective resolution of
the extension of `π_* Λ` by zero. The coefficients are killed by a power of a prime number other than the
characteristic. -/
def ComputesCohomology (F : Points k H k →* Points k H k) {U L : Subgroup (Points k H k)}
    (hU : L ≤ Subgroup.normalizer (U : Set (Points k H k))) {Λ : Type u} [CommRing Λ]
    (C : CochainComplex (Rep.{u} Λ (ActingGroup F L)) ℤ) : Prop :=
  (∃ ℓ n : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 ∧ (ℓ : Λ) ^ n = 0) ∧
    ∃ (Z : Scheme.{u}) (j : Spec (.of (quotientRing F hU)) ⟶ Z) (f : Z ⟶ Spec (.of k))
      (_ : IsOpenImmersion j) (_ : IsCompletion j f)
      (I : InjectiveResolution ((j.etaleExtensionByZero _).obj
        (EquivariantImage.sheaf (quotientMap F hU) (deck F hU) Λ)))
      (h : toModules C ⟶ j.compactSupportSectionsComplex f I),
      j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (quotientRing F hU))) ∧ QuasiIso h

end ComplementaryLemmas.DeligneLusztig
