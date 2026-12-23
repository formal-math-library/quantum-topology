/-
Tests for monoidal bimodules over braided categories.
-/
import Canon.Lemmas.DeligneProduct.BraidedExtension
import Canon.Lemmas.DeligneProduct.PureTensorIso
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.DeligneProduct.Variables
import Canon.Lemmas.DrinfeldCenter.EmbeddingPair
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.TensorCat.CentralBimoduleClosed
import Canon.Lemmas.TensorCat.EvaluationLines
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.IdentityClosed
import Canon.Lemmas.TensorCat.PointedColimit
import Canon.Lemmas.TensorCat.Shimizu.CentreExact
import Canon.Lemmas.TensorCat.UnitTwistFunctor
import Canon.Lemmas.TensorCat.UnitTwistMonoidal
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.TensorCat.CentralBimodule
import Canon.TensorCat.CentralBimoduleIdentity
import Canon.Lemmas.PrTensor.CentralFunctor
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Tests for monoidal bimodules, their equivalence and closedness

* Values: the functor reverses a scalar self-braiding on the first factor and keeps it on the
  second; the images of the two factors centralize each other; the functor is bilinear.
* Examples: a linear braided category is a monoidal bimodule over itself, and in the pointed
  category of the bicharacter `2 ^ (x y)` on `ℤ/3` the two factors act by inverse scalars; the
  unit functor twisted by a pairing is a bimodule over trivially braided pointed categories.
* Non-example: the constant functor at the unit object underlies no monoidal bimodule.
* Equivalence is reflexive, symmetric and transitive and preserves isomorphy of values; twisting
  by a nontrivial pairing changes the class, and so does enlarging the carrier, while relabelling
  the degrees of the carrier does not: a pairing and its inverse give equivalent bimodules.
* Right exactness: with one variable fixed the functor keeps epimorphisms; evaluation at zero on
  lines over `ℚ[X]`, linear and braided, does not and underlies no bimodule.
* The source's datum: a right exact linear braided functor from a Deligne tensor product of the
  factors gives a bimodule, and the functor of a bimodule with abelian centre is such a functor
  on any Deligne tensor product, as is a braided one on any completion by direct sums.
* Closedness: given by a right exact linear functor on a Deligne tensor product, a bimodule is
  closed exactly when that functor is an equivalence; the semion category, with the reversed
  braiding, is a closed bimodule over itself; super vector spaces and the pointed model are not
  closed, so an abelian centre is not enough, and the centre of the carrier of a closed bimodule
  has a zero object.
* Equivalence respects the tensorators: changing one by a non-square sign changes the class.
-/

namespace TensorCat.CentralBimoduleSanity

noncomputable section

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v' u'

section Values

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B]

/-- The braiding of the unit object with itself is the identity. -/
theorem braiding_unit_unit (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
  simp [← unitors_equal]

/-- Value. If the braiding of `a` with itself is the scalar `q`, then that of `φ (a, 𝟙)` with
itself is the scalar `q⁻¹`: the first factor enters with the reversed braiding. -/
theorem braiding_left_of_scalar (P : CentralBimodule.{w, v', u'} k A B) (a : A) (q : kˣ)
    (h : (β_ a a).hom = (q : k) • 𝟙 (a ⊗ a)) :
    (β_ (P.functor.obj (a, 𝟙_ B)) (P.functor.obj (a, 𝟙_ B))).hom =
      ((q⁻¹ : kˣ) : k) • 𝟙 _ := by
  have hrev : (β_ a a).inv = ((q⁻¹ : kˣ) : k) • 𝟙 (a ⊗ a) := by
    rw [← cancel_epi (β_ a a).hom, Iso.hom_inv_id, h, Linear.smul_comp, Category.id_comp,
      smul_smul, Units.mul_inv, one_smul]
  have hlin := P.linear_left (𝟙_ B ⊗ 𝟙_ B)
  have hT : P.functor.map (Prod.mkHom (β_ a a).inv (β_ (𝟙_ B) (𝟙_ B)).hom) =
      ((q⁻¹ : kˣ) : k) • 𝟙 (P.functor.obj (a ⊗ a, 𝟙_ B ⊗ 𝟙_ B)) := by
    rw [hrev, braiding_unit_unit]
    exact ((Prod.sectL A (𝟙_ B ⊗ 𝟙_ B) ⋙ P.functor).map_smul ((q⁻¹ : kˣ) : k)
      (𝟙 (a ⊗ a))).trans (congrArg _ ((Prod.sectL A (𝟙_ B ⊗ 𝟙_ B) ⋙ P.functor).map_id _))
  have h0 : μ P.functor (a, 𝟙_ B) (a, 𝟙_ B) ≫
      P.functor.map (Prod.mkHom (β_ a a).inv (β_ (𝟙_ B) (𝟙_ B)).hom) =
      (β_ (P.functor.obj (a, 𝟙_ B)) (P.functor.obj (a, 𝟙_ B))).hom ≫
        μ P.functor (a, 𝟙_ B) (a, 𝟙_ B) := P.isProdBraided a a (𝟙_ B) (𝟙_ B)
  rw [hT, Linear.comp_smul] at h0
  rw [← cancel_mono (μ P.functor (a, 𝟙_ B) (a, 𝟙_ B)), ← h0, Linear.smul_comp, Category.id_comp]
  exact congrArg _ (Category.comp_id _)

/-- Value. If the braiding of `b` with itself is the scalar `q`, then that of `φ (𝟙, b)` with
itself is the same scalar. -/
theorem braiding_right_of_scalar (P : CentralBimodule.{w, v', u'} k A B) (b : B) (q : k)
    (h : (β_ b b).hom = q • 𝟙 (b ⊗ b)) :
    (β_ (P.functor.obj (𝟙_ A, b)) (P.functor.obj (𝟙_ A, b))).hom = q • 𝟙 _ := by
  have hinv : (β_ (𝟙_ A) (𝟙_ A)).inv = 𝟙 _ := by
    rw [← cancel_epi (β_ (𝟙_ A) (𝟙_ A)).hom, Iso.hom_inv_id, Category.comp_id, braiding_unit_unit]
  have hlin := P.linear_right (𝟙_ A ⊗ 𝟙_ A)
  have hT : P.functor.map (Prod.mkHom (β_ (𝟙_ A) (𝟙_ A)).inv (β_ b b).hom) =
      q • 𝟙 (P.functor.obj (𝟙_ A ⊗ 𝟙_ A, b ⊗ b)) := by
    rw [hinv, h]
    exact ((Prod.sectR (𝟙_ A ⊗ 𝟙_ A) B ⋙ P.functor).map_smul q (𝟙 (b ⊗ b))).trans
      (congrArg _ ((Prod.sectR (𝟙_ A ⊗ 𝟙_ A) B ⋙ P.functor).map_id _))
  have h0 : μ P.functor (𝟙_ A, b) (𝟙_ A, b) ≫
      P.functor.map (Prod.mkHom (β_ (𝟙_ A) (𝟙_ A)).inv (β_ b b).hom) =
      (β_ (P.functor.obj (𝟙_ A, b)) (P.functor.obj (𝟙_ A, b))).hom ≫
        μ P.functor (𝟙_ A, b) (𝟙_ A, b) := P.isProdBraided (𝟙_ A) (𝟙_ A) b b
  rw [hT, Linear.comp_smul] at h0
  rw [← cancel_mono (μ P.functor (𝟙_ A, b) (𝟙_ A, b)), ← h0, Linear.smul_comp, Category.id_comp]
  exact congrArg _ (Category.comp_id _)

/-- Value. The images of the two factors centralize each other in the centre. -/
theorem centralize_left_right (P : CentralBimodule.{w, v', u'} k A B) (a : A) (b : B) :
    Centralize (P.functor.obj (a, 𝟙_ B)) (P.functor.obj (𝟙_ A, b)) :=
  @PrTensorLemmas.centralize_sectL_sectR A _ _ (reverseBraiding A) B _ _ _
    (DrinfeldCenter P.carrier) _ _ _ P.functor _ P.isProdBraided a b

/-- Value. The functor is bilinear: scalars on the two factors multiply. -/
theorem map_smul_smul (P : CentralBimodule.{w, v', u'} k A B) {a a' : A} {b b' : B}
    (r s : k) (f : a ⟶ a') (g : b ⟶ b') :
    P.functor.map (Prod.mkHom (r • f) (s • g)) = (r * s) • P.functor.map (Prod.mkHom f g) := by
  have := P.linear_left b
  have := P.linear_right a'
  have hfac : ∀ (f : a ⟶ a') (g : b ⟶ b'),
      Prod.mkHom f g = Prod.mkHom f (𝟙 b) ≫ Prod.mkHom (𝟙 a') g := fun f g =>
    Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm
  rw [hfac, hfac f g, P.functor.map_comp, P.functor.map_comp]
  have hl : P.functor.map (Prod.mkHom (r • f) (𝟙 b)) = r • P.functor.map (Prod.mkHom f (𝟙 b)) :=
    (Prod.sectL A b ⋙ P.functor).map_smul r f
  have hr : P.functor.map (Prod.mkHom (𝟙 a') (s • g)) =
      s • P.functor.map (Prod.mkHom (𝟙 a') g) :=
    (Prod.sectR a' B ⋙ P.functor).map_smul s g
  rw [hl, hr, Linear.smul_comp, Linear.comp_smul, smul_smul]

/-- Value. The functor is biadditive: sums on the two factors expand. -/
theorem map_add_add (P : CentralBimodule.{w, v', u'} k A B) {a a' : A} {b b' : B}
    (f f' : a ⟶ a') (g g' : b ⟶ b') :
    P.functor.map (Prod.mkHom (f + f') (g + g')) =
      P.functor.map (Prod.mkHom f g) + P.functor.map (Prod.mkHom f g') +
        P.functor.map (Prod.mkHom f' g) + P.functor.map (Prod.mkHom f' g') := by
  have := P.additive_left b
  have := P.additive_right a'
  have hfac : ∀ (f : a ⟶ a') (g : b ⟶ b'), P.functor.map (Prod.mkHom f g) =
      P.functor.map (Prod.mkHom f (𝟙 b)) ≫ P.functor.map (Prod.mkHom (𝟙 a') g) := fun f g =>
    (congrArg P.functor.map
      (Prod.ext (Category.comp_id f).symm (Category.id_comp g).symm)).trans (P.functor.map_comp _ _)
  have hl : P.functor.map (Prod.mkHom (f + f') (𝟙 b)) =
      P.functor.map (Prod.mkHom f (𝟙 b)) + P.functor.map (Prod.mkHom f' (𝟙 b)) :=
    (Prod.sectL A b ⋙ P.functor).map_add
  have hr : P.functor.map (Prod.mkHom (𝟙 a') (g + g')) =
      P.functor.map (Prod.mkHom (𝟙 a') g) + P.functor.map (Prod.mkHom (𝟙 a') g') :=
    (Prod.sectR a' B ⋙ P.functor).map_add
  rw [hfac, hl, hr, hfac f g, hfac f g', hfac f' g, hfac f' g']
  simp only [Preadditive.add_comp, Preadditive.comp_add]
  abel

/-- Non-example. A functor to the centre that sends every pair of morphisms to an identity
underlies no monoidal bimodule, as soon as the unit object of the carrier is non-zero. -/
theorem functor_ne_const (P : CentralBimodule.{w, v', u'} k A B)
    (h : 𝟙 (𝟙_ (DrinfeldCenter P.carrier)) ≠ 0) :
    P.functor ≠ (Functor.const (A × B)).obj (𝟙_ (DrinfeldCenter P.carrier)) := fun e => by
  have hadd := P.additive_left (𝟙_ B)
  have h0 : (Prod.sectL A (𝟙_ B) ⋙ P.functor).map (0 : 𝟙_ A ⟶ 𝟙_ A) = 0 :=
    (Prod.sectL A (𝟙_ B) ⋙ P.functor).map_zero _ _
  rw [e] at h0
  exact h h0

/-- Property. Every monoidal bimodule is equivalent to itself. -/
theorem isEquivalent_refl (P : CentralBimodule.{w, v', u'} k A B) :
    CentralBimodule.IsEquivalent P P := by
  refine ⟨𝟭 _, inferInstance, ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance, Iso.refl _, ?_, fun x U => ?_⟩
  · constructor
    · simp
      rfl
    · intro X Y
      simp
      rfl
  · change 𝟙 _ ▷ U ≫ _ = 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ U ◁ 𝟙 _
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    rfl

/-- Property. An equivalence of bimodules preserves isomorphy of values in the centres: it
transports the half-braidings as well as the objects. -/
theorem nonempty_iso_of_isEquivalent {P Q : CentralBimodule.{w, v', u'} k A B}
    (h : CentralBimodule.IsEquivalent P Q) (x y : A × B)
    (i : P.functor.obj x ≅ P.functor.obj y) : Nonempty (Q.functor.obj x ≅ Q.functor.obj y) := by
  obtain ⟨F, hF, -, hEq, e, -, hc⟩ := h
  let g : (DrinfeldCenter.forget Q.carrier).obj (Q.functor.obj x) ≅
      (DrinfeldCenter.forget Q.carrier).obj (Q.functor.obj y) :=
    (e.app x).symm ≪≫ F.mapIso ((DrinfeldCenter.forget P.carrier).mapIso i) ≪≫ e.app y
  have hg : ∀ U : P.carrier,
      g.hom ▷ F.obj U ≫ (DrinfeldCenter.halfBraiding (Q.functor.obj y) (F.obj U)).hom =
        (DrinfeldCenter.halfBraiding (Q.functor.obj x) (F.obj U)).hom ≫ F.obj U ◁ g.hom := by
    intro U
    rw [← cancel_epi (e.hom.app x ▷ F.obj U), reassoc_of% (hc x U), ← comp_whiskerRight_assoc]
    have hm : e.hom.app x ≫ g.hom =
        F.map ((DrinfeldCenter.forget P.carrier).map i.hom) ≫ e.hom.app y := by
      simp [g]
    rw [hm, comp_whiskerRight_assoc, hc y U, μ_natural_left_assoc, ← F.map_comp_assoc,
      DrinfeldCenter.halfBraiding_comm i.hom U, F.map_comp_assoc, ← δ_natural_right_assoc,
      ← whiskerLeft_comp, ← whiskerLeft_comp, hm]
  have hall : ∀ V : Q.carrier,
      g.hom ▷ V ≫ (DrinfeldCenter.halfBraiding (Q.functor.obj y) V).hom =
        (DrinfeldCenter.halfBraiding (Q.functor.obj x) V).hom ≫ V ◁ g.hom := by
    intro V
    obtain ⟨U, ⟨j⟩⟩ : ∃ U, Nonempty (F.obj U ≅ V) := Functor.EssSurj.mem_essImage (F := F) V
    rw [← cancel_epi (_ ◁ j.hom), whisker_exchange_assoc,
      DrinfeldCenter.halfBraiding_naturality, reassoc_of% (hg U),
      DrinfeldCenter.halfBraiding_naturality_assoc, whisker_exchange]
  let f : Q.functor.obj x ⟶ Q.functor.obj y := DrinfeldCenter.homMk g.hom hall
  have : IsIso ((DrinfeldCenter.forget Q.carrier).map f) := g.isIso_hom
  have := isIso_of_reflects_iso f (DrinfeldCenter.forget Q.carrier)
  exact ⟨asIso f⟩

/-- Property. If all objects of the carrier are isomorphic, then so are those of the carrier of
an equivalent bimodule. -/
theorem nonempty_iso_carrier_of_isEquivalent {P Q : CentralBimodule.{w, v', u'} k A B}
    (h : CentralBimodule.IsEquivalent P Q) (hP : ∀ U V : P.carrier, Nonempty (U ≅ V))
    (U V : Q.carrier) : Nonempty (U ≅ V) := by
  obtain ⟨F, -, -, hEq, -⟩ := h
  obtain ⟨U', ⟨i⟩⟩ : ∃ U', Nonempty (F.obj U' ≅ U) := Functor.EssSurj.mem_essImage (F := F) U
  obtain ⟨V', ⟨j⟩⟩ : ∃ V', Nonempty (F.obj V' ≅ V) := Functor.EssSurj.mem_essImage (F := F) V
  obtain ⟨l⟩ := hP U' V'
  exact ⟨i.symm ≪≫ F.mapIso l ≪≫ j⟩

end Values

section Source

universe u₃

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type u₃} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] {T : A × B ⥤ D} [T.Monoidal]

omit [MonoidalCategory A] [BraidedCategory A] [MonoidalCategory B] [BraidedCategory B] in
/-- A functor of two variables with right exact bilinear curried form is right exact linear in
its first variable. -/
theorem isRightExactLinear_sectL {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    {T : A × B ⥤ D} (hT : IsRightExactBilinear k (Functor.curry.obj T)) (b : B) :
    IsRightExactLinear k (Prod.sectL A b ⋙ T) :=
  (hT.2 b).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    change T.map _ ≫ 𝟙 _ = 𝟙 _ ≫ T.map _
    rw [Category.comp_id, Category.id_comp])

omit [MonoidalCategory A] [BraidedCategory A] [MonoidalCategory B] [BraidedCategory B] in
/-- A functor of two variables with right exact bilinear curried form is right exact linear in
its second variable. -/
theorem isRightExactLinear_sectR {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    {T : A × B ⥤ D} (hT : IsRightExactBilinear k (Functor.curry.obj T)) (a : A) :
    IsRightExactLinear k (Prod.sectR a B ⋙ T) :=
  (hT.1 a).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    change T.map _ ≫ 𝟙 _ = 𝟙 _ ≫ T.map _
    rw [Category.comp_id, Category.id_comp])

/-- Example. The source's datum gives a monoidal bimodule: a right exact linear braided functor
to the centre out of the Deligne tensor product of the two factors, the first with the reversed
braiding. -/
def ofDeligneFunctor {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [BraidedCategory D] {T : A × B ⥤ D} [T.Monoidal]
    (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (hb : letI := reverseBraiding A; IsProdBraided T) (M : LinearMonoidalCat.{w, v, u'} k)
    (Φ : D ⥤ DrinfeldCenter M) [Φ.Braided] [Φ.Additive] [Φ.Linear k]
    [Limits.PreservesFiniteColimits Φ] :
    CentralBimodule.{w, v, u'} k A B where
  carrier := M
  functor := T ⋙ Φ
  preservesFiniteColimits_left b :=
    haveI := (isRightExactLinear_sectL hT.isRightExactBilinear b).2.2
    (Limits.comp_preservesFiniteColimits (Prod.sectL A b ⋙ T) Φ :)
  preservesFiniteColimits_right a :=
    haveI := (isRightExactLinear_sectR hT.isRightExactBilinear a).2.2
    (Limits.comp_preservesFiniteColimits (Prod.sectR a B ⋙ T) Φ :)
  additive_left b :=
    haveI := (isRightExactLinear_sectL hT.isRightExactBilinear b).1
    (inferInstance : ((Prod.sectL A b ⋙ T) ⋙ Φ).Additive)
  linear_left b :=
    haveI := (isRightExactLinear_sectL hT.isRightExactBilinear b).1
    haveI := (isRightExactLinear_sectL hT.isRightExactBilinear b).2.1
    (inferInstance : ((Prod.sectL A b ⋙ T) ⋙ Φ).Linear k)
  additive_right a :=
    haveI := (isRightExactLinear_sectR hT.isRightExactBilinear a).1
    (inferInstance : ((Prod.sectR a B ⋙ T) ⋙ Φ).Additive)
  linear_right a :=
    haveI := (isRightExactLinear_sectR hT.isRightExactBilinear a).1
    haveI := (isRightExactLinear_sectR hT.isRightExactBilinear a).2.1
    (inferInstance : ((Prod.sectR a B ⋙ T) ⋙ Φ).Linear k)
  isProdBraided := by
    intro X X' Y Y'
    let _ : BraidedCategory A := reverseBraiding A
    simp only [comp_μ, Category.assoc]
    rw [Functor.comp_map, ← Φ.map_comp, hb X X' Y Y', Φ.map_comp, ← Category.assoc,
      Functor.LaxBraided.braided, Category.assoc]
    rfl

/-- A functor of two variables that is bilinear and braided for the product braiding extends to
any braided Deligne product of its factors. -/
theorem exists_functor_of_isProdBraided {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [instA : BraidedCategory A]
    [MonoidalPreadditive B] [MonoidalLinear k B] [MonoidalPreadditive D]
    {E : Type*} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] [BraidedCategory E] [Limits.HasFiniteBiproducts E]
    {φ : A × B ⥤ E} [φ.Monoidal] (hφ : IsProdBraided φ)
    (hl : (Prod.sectL A (𝟙_ B) ⋙ φ).Additive) (hr : (Prod.sectR (𝟙_ A) B ⋙ φ).Additive)
    (hll : (Prod.sectL A (𝟙_ B) ⋙ φ).Linear k) (hlr : (Prod.sectR (𝟙_ A) B ⋙ φ).Linear k)
    {T : A × B ⥤ D} [T.Monoidal] (hT : IsDeligneProduct k T) (hb : IsProdBraided T) :
    ∃ (Φ : D ⥤ E) (_ : Φ.Braided), Φ.Additive ∧ Φ.Linear k ∧
      ∀ x, Nonempty (Φ.obj (T.obj x) ≅ φ.obj x) := by
  have : Fact (IsProdBraided φ) := ⟨hφ⟩
  have : (fstFunctor φ).Additive := ⟨hl.map_add⟩
  have : (sndFunctor φ).Additive := ⟨hr.map_add⟩
  have : (fstFunctor φ).Linear k := { map_smul := fun f r => hll.map_smul f r }
  have : (sndFunctor φ).Linear k := { map_smul := fun f r => hlr.map_smul f r }
  obtain ⟨Φ, hΦb, hΦa, hΦl, h⟩ := hT.exists_braided_extension hb (fstFunctor φ) (sndFunctor φ)
    fun X Y => PrTensorLemmas.centralize_sectL_sectR hφ X Y
  exact ⟨Φ, hΦb, hΦa, hΦl, fun x => ⟨(h x.1 x.2).some ≪≫ (PrTensorLemmas.prodSectIso φ).app x⟩⟩

/-- Characterisation. A monoidal bimodule is the source's notion: its functor extends to a
linear braided functor on any Deligne product of the factors, the first with the reversed
braiding. -/
theorem exists_functor_of_deligneProduct [MonoidalPreadditive A] [MonoidalLinear k A]
    [MonoidalPreadditive B] [MonoidalLinear k B] [MonoidalPreadditive D]
    (P : CentralBimodule.{w, v, u'} k A B) [Limits.HasFiniteBiproducts P.carrier]
    (hT : IsDeligneProduct k T) (hb : letI := reverseBraiding A; IsProdBraided T) :
    ∃ (Φ : D ⥤ DrinfeldCenter P.carrier) (_ : Φ.Braided), Φ.Additive ∧ Φ.Linear k ∧
      ∀ x, Nonempty (Φ.obj (T.obj x) ≅ P.functor.obj x) :=
  have : Limits.HasFiniteBiproducts (DrinfeldCenter P.carrier) :=
    CenterBiproduct.hasFiniteBiproducts
  exists_functor_of_isProdBraided (instA := reverseBraiding A) P.isProdBraided
    (P.additive_left _) (P.additive_right _) (P.linear_left _) (P.linear_right _) hT hb

/-- A right exact bilinear functor to an abelian category factors through a Deligne tensor
product by a right exact linear functor. -/
theorem exists_rightExactLinear_of_bilinear {A B D L : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] [Category.{v} B] [Preadditive B] [Linear k B] [Category.{v} D] [Preadditive D]
    [Linear k D] [Category.{v} L] [Preadditive L] [Linear k L] {T : A × B ⥤ D}
    (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {U : A × B ⥤ L}
    (hU : IsRightExactBilinear k (Functor.curry.obj U)) :
    ∃ Φ : D ⥤ L, IsRightExactLinear k Φ ∧ Nonempty (T ⋙ Φ ≅ U) := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let F := postcompBilinear k L (Functor.curry.obj T) hT.isRightExactBilinear
  refine ⟨(F.objPreimage ⟨Functor.curry.obj U, hU⟩).obj,
    (F.objPreimage ⟨Functor.curry.obj U, hU⟩).property, ⟨?_⟩⟩
  exact (Functor.currying.counitIso.app _).symm ≪≫
    Functor.uncurry.mapIso ((ObjectProperty.ι _).mapIso
      (F.objObjPreimageIso ⟨Functor.curry.obj U, hU⟩)) ≪≫
      Functor.currying.counitIso.app U

/-- Characterisation. When the centre of the carrier is abelian, the functor of a monoidal
bimodule is, on any Deligne tensor product of the factors, one right exact linear functor. -/
theorem exists_rightExactLinear_of_deligneTensorProduct {A : Type (max u v)} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type (max u v)}
    [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B]
    {D : Type (max u v)} [Category.{v} D] [Preadditive D] [Linear k D] {T : A × B ⥤ D}
    (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (P : CentralBimodule.{w, v, u} k A B)
    (hP : ∃ a : Abelian (DrinfeldCenter P.carrier),
      a.toPreadditive = (inferInstance : Preadditive (DrinfeldCenter P.carrier))) :
    ∃ Φ : D ⥤ DrinfeldCenter P.carrier, IsRightExactLinear k Φ ∧
      Nonempty (T ⋙ Φ ≅ P.functor) := by
  have hB : IsRightExactBilinear k (Functor.curry.obj P.functor) :=
    ⟨fun x => (show IsRightExactLinear k (Prod.sectR x B ⋙ P.functor) from
        ⟨P.additive_right x, P.linear_right x, P.preservesFiniteColimits_right x⟩).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change P.functor.map _ ≫ 𝟙 _ = 𝟙 _ ≫ P.functor.map _
          rw [Category.comp_id, Category.id_comp]),
      fun y => (show IsRightExactLinear k (Prod.sectL A y ⋙ P.functor) from
        ⟨P.additive_left y, P.linear_left y, P.preservesFiniteColimits_left y⟩).of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
          change P.functor.map _ ≫ 𝟙 _ = 𝟙 _ ≫ P.functor.map _
          rw [Category.comp_id, Category.id_comp])⟩
  exact exists_rightExactLinear_of_bilinear hT hP hB

/-- The source's notion. On a Deligne tensor product `T` of the factors let the functor of a
bimodule be a right exact linear functor `Φ` into the centre of the carrier: the bimodule is
closed exactly when `Φ` is an equivalence. -/
theorem isClosed_iff_isEquivalence {A : Type (max u v)} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type (max u v)} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {D : Type (max u v)}
    [Category.{v} D] [Preadditive D] [Linear k D] {T : A × B ⥤ D}
    (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (P : CentralBimodule.{w, v, u} k A B) (Φ : D ⥤ DrinfeldCenter P.carrier)
    (hΦ : IsRightExactLinear k Φ) (e : T ⋙ Φ ≅ P.functor) :
    CentralBimodule.IsClosed P ↔ Φ.IsEquivalence := by
  let i : Functor.curry.obj T ⋙ (Functor.whiskeringRight B D _).obj Φ ≅
      Functor.curry.obj P.functor :=
    NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _))
      ≪≫ Functor.curry.mapIso e
  exact CentralBimodule.isClosed_iff_isEquivalence P hT Φ hΦ i

/-- The source's notion without a chosen functor: a bimodule is closed exactly when, on one
Deligne tensor product of the factors, it is given by a right exact linear equivalence with the
centre of the carrier. -/
theorem isClosed_iff_exists_isEquivalence {A : Type (max u v)} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type (max u v)} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {D : Type (max u v)}
    [Category.{v} D] [Preadditive D] [Linear k D] {T : A × B ⥤ D}
    (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (P : CentralBimodule.{w, v, u} k A B) :
    CentralBimodule.IsClosed P ↔ ∃ Φ : D ⥤ DrinfeldCenter P.carrier,
      IsRightExactLinear k Φ ∧ Φ.IsEquivalence ∧ Nonempty (T ⋙ Φ ≅ P.functor) := by
  constructor
  · intro h
    obtain ⟨Φ, hΦ, ⟨e⟩⟩ := exists_rightExactLinear_of_deligneTensorProduct hT P h.abelian
    exact ⟨Φ, hΦ, (isClosed_iff_isEquivalence hT P Φ hΦ e).1 h, ⟨e⟩⟩
  · rintro ⟨Φ, hΦ, hΦ', ⟨e⟩⟩
    exact (isClosed_iff_isEquivalence hT P Φ hΦ e).2 hΦ'

/-- The bimodule of a right exact linear braided functor out of the Deligne tensor product of
the factors is closed exactly when that functor is an equivalence. -/
theorem isClosed_ofDeligneFunctor_iff {A : Type (max u v)} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [BraidedCategory A] {B : Type (max u v)} [Category.{v} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] {D : Type (max u v)}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    {T : A × B ⥤ D} [T.Monoidal] (hT : IsDeligneTensorProduct k (Functor.curry.obj T))
    (hb : letI := reverseBraiding A; IsProdBraided T) (M : LinearMonoidalCat.{w, v, u} k)
    (Φ : D ⥤ DrinfeldCenter M) [Φ.Braided] [Φ.Additive] [Φ.Linear k]
    [Limits.PreservesFiniteColimits Φ] :
    CentralBimodule.IsClosed (ofDeligneFunctor hT hb M Φ) ↔ Φ.IsEquivalence :=
  isClosed_iff_isEquivalence hT (ofDeligneFunctor hT hb M Φ) Φ
    ⟨‹Φ.Additive›, ‹Φ.Linear k›, ‹Limits.PreservesFiniteColimits Φ›⟩ (Iso.refl _)

end Source

section RightExact

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B]

/-- Property. With the second variable fixed the functor keeps epimorphisms. -/
theorem epi_map_left (P : CentralBimodule.{w, v', u'} k A B) {a a' : A} (f : a ⟶ a') [Epi f]
    (b : B) : Epi (P.functor.map (X := (a, b)) (Y := (a', b)) (Prod.mkHom f (𝟙 b))) :=
  haveI := P.preservesFiniteColimits_left b
  (inferInstance : Epi ((Prod.sectL A b ⋙ P.functor).map f))

/-- Property. With the first variable fixed the functor keeps epimorphisms. -/
theorem epi_map_right (P : CentralBimodule.{w, v', u'} k A B) (a : A) {b b' : B} (g : b ⟶ b')
    [Epi g] : Epi (P.functor.map (X := (a, b)) (Y := (a, b')) (Prod.mkHom (𝟙 a) g)) :=
  haveI := P.preservesFiniteColimits_right a
  (inferInstance : Epi ((Prod.sectR a B ⋙ P.functor).map g))

open EvaluationLines in
attribute [local instance] EvaluationLines.linear EvaluationLines.monoidal in
/-- Non-example. Evaluation at zero of two copies of the lines over `ℚ[X]` is linear in each
variable and braided, and underlies no monoidal bimodule: it does not keep the epimorphism `X`. -/
theorem not_epimorphism_preserving_evaluation :
    (∀ b, (Prod.sectL PolyLine b ⋙ EvaluationLines.functor).Linear ℚ) ∧
      (letI := reverseBraiding PolyLine; IsProdBraided EvaluationLines.functor) ∧
      EvaluationLines.functor.map (X := (line, line)) (Y := (line, line))
          (Prod.mkHom ofX (𝟙 line)) = 0 ∧
        𝟙 (EvaluationLines.functor.obj (line, line)) ≠ 0 ∧
        ∀ P : CentralBimodule.{0, 0, 0} ℚ PolyLine PolyLine,
          P.functor.map (X := (line, line)) (Y := (line, line)) (Prod.mkHom ofX (𝟙 line)) = 0 →
            𝟙 (P.functor.obj (line, line)) = 0 := by
  refine ⟨linear_left, isProdBraided_reverse, UnitTwist.hom_ext ?_, fun h => ?_, fun P hP => ?_⟩
  · change (Polynomial.X : Polynomial ℚ).eval 0 * (1 : Polynomial ℚ).eval 0 = 0
    rw [Polynomial.eval_X, zero_mul]
  · exact one_ne_zero (α := ℚ)
      (congrArg (fun m => Pointed.scalar ((DrinfeldCenter.forget RatLine).map m)) h)
  · have := epi_ofX
    have h := (epi_map_left P ofX line).left_cancellation (𝟙 _) 0
    rw [hP] at h
    exact h (by simp)

end RightExact

section Equivalence

section HalfBraidings

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {E : Type u'} [Category.{v'} E] [MonoidalCategory E]

/-- The morphism `F X ⟶ Y` carries the image of the half-braiding of `X` to that of `Y` at the
values of `F`. -/
def CarriesHalfBraiding (F : C ⥤ D) [F.Monoidal] (X : DrinfeldCenter C) (Y : DrinfeldCenter D)
    (m : F.obj ((DrinfeldCenter.forget C).obj X) ⟶ (DrinfeldCenter.forget D).obj Y) : Prop :=
  ∀ U : C, m ▷ F.obj U ≫ (DrinfeldCenter.halfBraiding Y (F.obj U)).hom =
    μ F ((DrinfeldCenter.forget C).obj X) U ≫ F.map (DrinfeldCenter.halfBraiding X U).hom ≫
      δ F U ((DrinfeldCenter.forget C).obj X) ≫ F.obj U ◁ m

/-- Composites carry half-braidings. -/
theorem CarriesHalfBraiding.comp {F : C ⥤ D} [F.Monoidal] {G : D ⥤ E} [G.Monoidal]
    {X : DrinfeldCenter C} {Y : DrinfeldCenter D} {Z : DrinfeldCenter E} {m} {n}
    (hm : CarriesHalfBraiding F X Y m) (hn : CarriesHalfBraiding G Y Z n) :
    CarriesHalfBraiding (F ⋙ G) X Z (G.map m ≫ n) := by
  intro U
  simp only [Functor.comp_obj, Functor.comp_map, comp_μ, comp_δ, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hn (F.obj U), μ_natural_left_assoc, ← G.map_comp_assoc, hm U]
  simp only [Functor.map_comp, Category.assoc, ← δ_natural_right_assoc]

/-- Inverses carry half-braidings: by naturality it is enough to look at the values of the
functor. -/
theorem CarriesHalfBraiding.symm {e : C ≌ D} [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] {X : DrinfeldCenter C} {Y : DrinfeldCenter D}
    (m : e.functor.obj ((DrinfeldCenter.forget C).obj X) ≅ (DrinfeldCenter.forget D).obj Y)
    (hm : CarriesHalfBraiding e.functor X Y m.hom) :
    CarriesHalfBraiding e.inverse Y X
      (e.inverse.map m.inv ≫ e.unitIso.inv.app ((DrinfeldCenter.forget C).obj X)) := by
  have hη : CarriesHalfBraiding (e.functor ⋙ e.inverse) X X
      (e.unitIso.inv.app ((DrinfeldCenter.forget C).obj X)) := by
    intro U
    have hn := e.unitIso.inv.naturality (DrinfeldCenter.halfBraiding X U).hom
    have h1 := NatTrans.IsMonoidal.tensor (τ := e.unitIso.inv) ((DrinfeldCenter.forget C).obj X) U
    have h2 := NatTrans.IsMonoidal.tensor (τ := e.unitIso.inv) U ((DrinfeldCenter.forget C).obj X)
    simp only [Functor.id_obj, Functor.LaxMonoidal.id_μ, Category.comp_id] at h1 h2
    simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hn ⊢
    have h2' : δ (e.functor ⋙ e.inverse) U ((DrinfeldCenter.forget C).obj X) ≫
        (e.unitIso.inv.app U ⊗ₘ e.unitIso.inv.app ((DrinfeldCenter.forget C).obj X)) =
          e.unitIso.inv.app (U ⊗ (DrinfeldCenter.forget C).obj X) := by
      rw [← h2, Functor.Monoidal.δ_μ_assoc]
    rw [← cancel_mono (e.unitIso.inv.app U ▷ (DrinfeldCenter.forget C).obj X)]
    simp only [Category.assoc]
    rw [← DrinfeldCenter.halfBraiding_naturality, ← tensorHom_def_assoc, ← tensorHom_def',
      h2', hn, ← Category.assoc, h1]
    rfl
  have key : ∀ U : C, (e.inverse.map m.inv ≫ e.unitIso.inv.app _) ▷
      e.inverse.obj (e.functor.obj U) ≫
        (DrinfeldCenter.halfBraiding X (e.inverse.obj (e.functor.obj U))).hom =
      μ e.inverse _ _ ≫ e.inverse.map (DrinfeldCenter.halfBraiding Y (e.functor.obj U)).hom ≫
        δ e.inverse _ _ ≫ e.inverse.obj (e.functor.obj U) ◁
          (e.inverse.map m.inv ≫ e.unitIso.inv.app _) := by
    intro U
    have hU := hη U
    simp only [Functor.comp_obj, Functor.comp_map, comp_μ, comp_δ, Category.assoc] at hU
    rw [← cancel_epi (e.inverse.map m.hom ▷ e.inverse.obj (e.functor.obj U)),
      ← comp_whiskerRight_assoc, ← e.inverse.map_comp_assoc, m.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, hU, μ_natural_left_assoc,
      ← e.inverse.map_comp_assoc (m.hom ▷ _), hm U]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, ← δ_natural_right_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, ← e.inverse.map_comp_assoc m.hom, m.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  intro V
  let j : e.functor.obj (e.inverse.obj V) ≅ V := e.counitIso.app V
  rw [← cancel_epi (_ ◁ e.inverse.map j.hom), whisker_exchange_assoc,
    DrinfeldCenter.halfBraiding_naturality, reassoc_of% (key (e.inverse.obj V)),
    μ_natural_right_assoc, ← e.inverse.map_comp_assoc (_ ◁ j.hom),
    DrinfeldCenter.halfBraiding_naturality, e.inverse.map_comp_assoc, ← δ_natural_left_assoc,
    whisker_exchange]

end HalfBraidings

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [BraidedCategory B]

/-- Property. Equivalence of monoidal bimodules is transitive. -/
theorem isEquivalent_trans {P Q S : CentralBimodule.{w, v', u'} k A B}
    (h₁ : CentralBimodule.IsEquivalent P Q) (h₂ : CentralBimodule.IsEquivalent Q S) :
    CentralBimodule.IsEquivalent P S := by
  obtain ⟨F, hF, hFt, hFe, e₁, he₁, hc₁⟩ := h₁
  obtain ⟨G, hG, hGt, hGe, e₂, he₂, hc₂⟩ := h₂
  refine ⟨F ⋙ G, inferInstance, hFt.comp hGt, inferInstance,
    NatIso.ofComponents (fun x => G.mapIso (e₁.app x) ≪≫ e₂.app x) (fun {x y} f => ?_), ?_,
    fun x => CarriesHalfBraiding.comp (hc₁ x) (hc₂ x)⟩
  · change G.map _ ≫ G.map (e₁.hom.app y) ≫ e₂.hom.app y =
      (G.map (e₁.hom.app x) ≫ e₂.hom.app x) ≫ _
    rw [← G.map_comp_assoc]
    erw [e₁.hom.naturality f]
    rw [G.map_comp_assoc, Category.assoc]
    exact congrArg _ (e₂.hom.naturality f)
  · refine ⟨?_, fun x y => ?_⟩
    · have h₁ := congrArg G.map he₁.unit
      have h₂ := he₂.unit
      simp only [Functor.comp_obj, Functor.comp_map, comp_ε, Functor.map_comp, Category.assoc,
        NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] at h₁ h₂ ⊢
      rw [reassoc_of% h₁, h₂]
    · have h₁ := congrArg G.map (he₁.tensor x y)
      have h₂ := he₂.tensor x y
      simp only [Functor.comp_obj, Functor.comp_map, comp_μ, Functor.map_comp, Category.assoc,
        NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] at h₁ h₂ ⊢
      rw [reassoc_of% h₁, ← μ_natural_assoc, h₂, tensorHom_comp_tensorHom_assoc]

/-- An equivalence of bimodules along a monoidal equivalence of the carriers has an inverse. -/
theorem isEquivalent_inverse {P Q : CentralBimodule.{w, v', u'} k A B} (E : P.carrier ≌ Q.carrier)
    [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal] [E.functor.Additive]
    [E.functor.Linear k]
    (e : P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ E.functor ≅
      Q.functor ⋙ DrinfeldCenter.forget Q.carrier)
    (he : NatTrans.IsMonoidal e.hom)
    (hc : ∀ x, CarriesHalfBraiding E.functor (P.functor.obj x) (Q.functor.obj x) (e.app x).hom) :
    CentralBimodule.IsEquivalent Q P := by
  let PU := P.functor ⋙ DrinfeldCenter.forget P.carrier
  let e' : Q.functor ⋙ DrinfeldCenter.forget Q.carrier ⋙ E.inverse ≅ PU :=
    NatIso.ofComponents
      (fun x => E.inverse.mapIso (e.app x).symm ≪≫ (E.unitIso.app (PU.obj x)).symm)
      (fun {x y} f => by
        change E.inverse.map _ ≫ E.inverse.map (e.inv.app y) ≫ E.unitIso.inv.app (PU.obj y) =
          (E.inverse.map (e.inv.app x) ≫ E.unitIso.inv.app (PU.obj x)) ≫ PU.map f
        have h1 := congrArg (E.inverse.map ·) (e.inv.naturality f)
        simp only [Functor.map_comp] at h1
        have h2 := E.unitIso.inv.naturality (PU.map f)
        exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ E.unitIso.inv.app (PU.obj y)) h1).trans
          (Category.assoc _ _ _)).trans
            ((congrArg (E.inverse.map (e.inv.app x) ≫ ·) h2).trans (Category.assoc _ _ _).symm)))
  refine ⟨E.inverse, inferInstance, IsTensorFunctor.of_isEquivalence E.inverse, inferInstance,
    e', ?_, fun x => CarriesHalfBraiding.symm (e := E) (e.app x) (hc x)⟩
  have hη : NatTrans.IsMonoidal E.unitIso.inv := inferInstance
  have hei : NatTrans.IsMonoidal e.inv := inferInstance
  refine ⟨?_, fun x y => ?_⟩
  · have h₁ := congrArg E.inverse.map hei.unit
    have h₂ := hη.unit
    have h₃ := E.unitIso.inv.naturality (ε PU)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map, comp_ε, id_ε,
      Functor.map_comp, Category.assoc, e', PU, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv] at h₁ h₂ h₃ ⊢
    rw [reassoc_of% h₁]
    erw [h₃, reassoc_of% h₂]
  · have h₁ := congrArg E.inverse.map (hei.tensor x y)
    have h₂ := hη.tensor (PU.obj x) (PU.obj y)
    have h₃ := E.unitIso.inv.naturality (μ PU x y)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map, comp_μ, id_μ,
      Functor.map_comp, Category.assoc, e', PU, NatIso.ofComponents_hom_app, Iso.trans_hom,
      Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.comp_id]
      at h₁ h₂ h₃ ⊢
    rw [reassoc_of% h₁, ← μ_natural_assoc]
    erw [h₃, reassoc_of% h₂, tensorHom_comp_tensorHom_assoc]

/-- Property. Equivalence of monoidal bimodules is symmetric. -/
theorem isEquivalent_symm {P Q : CentralBimodule.{w, v', u'} k A B}
    (h : CentralBimodule.IsEquivalent P Q) : CentralBimodule.IsEquivalent Q P := by
  obtain ⟨F, hF, hFt, hFe, e, he, hc⟩ := h
  let _ : F.asEquivalence.functor.Monoidal := hF
  let _ := F.asEquivalence.inverseMonoidal
  have := isMonoidal_inverseMonoidal F.asEquivalence
  have : F.asEquivalence.functor.Additive := hFt.additive
  have : F.asEquivalence.functor.Linear k := hFt.linear
  exact isEquivalent_inverse F.asEquivalence e he hc

end Equivalence

section Models

/-- The pointed category of a bicharacter over a field, as a linear monoidal category. -/
abbrev pointedCat {G : Type} {R : Type} [AddCommGroup G] [Field R] (b : Bicharacter G R) :
    LinearMonoidalCat.{0, 0, 0} R :=
  { carrier := Pointed b }

/-- Example. The pointed category of `2 ^ (x y)` on `ℤ/3` over `ℤ/7`, braided and not
symmetric, as a monoidal bimodule over itself. -/
def pointedIdentity [Fact (Nat.Prime 7)] :
    CentralBimodule.{0, 0, 0} (ZMod 7) (pointedCat Pointed.bicharThree)
      (pointedCat Pointed.bicharThree) :=
  @CentralBimodule.identity _ _ (pointedCat Pointed.bicharThree)
    (inferInstanceAs (BraidedCategory (Pointed Pointed.bicharThree)))
    fun _ => Pointed.preservesFiniteColimits (R := ZMod 7) _

/-- Value. In that bimodule the self-braiding scalar `2` of the object of degree one becomes
`4` on the first factor. -/
theorem scalar_braiding_pointedIdentity [Fact (Nat.Prime 7)] :
    Pointed.scalar ((DrinfeldCenter.forget (Pointed Pointed.bicharThree)).map
      (β_ (pointedIdentity.functor.obj (⟨1⟩, ⟨0⟩)) (pointedIdentity.functor.obj (⟨1⟩, ⟨0⟩))).hom) =
        (4 : ZMod 7) := by
  rfl

variable {G H R : Type} [AddCommGroup G] [AddCommGroup H] [Field R]

/-- Example. The unit functor twisted by a pairing of `G` and `H`: a monoidal bimodule over two
copies of the pointed category of `G` whose carrier is the pointed category of `H`. -/
def twistedUnit (c : UnitTwist.Pairing G H R) :
    CentralBimodule.{0, 0, 0} R (Pointed (Pointed.trivialBichar G R))
      (Pointed (Pointed.trivialBichar G R)) where
  carrier := pointedCat (Pointed.trivialBichar H R)
  functor := UnitTwist.functor c
  monoidal := UnitTwist.monoidal c
  preservesFiniteColimits_left b :=
    haveI := UnitTwist.linear_left c b
    Pointed.preservesFiniteColimits _
  preservesFiniteColimits_right a :=
    haveI := UnitTwist.linear_right c a
    Pointed.preservesFiniteColimits _
  additive_left := UnitTwist.additive_left c
  linear_left := UnitTwist.linear_left c
  additive_right := UnitTwist.additive_right c
  linear_right := UnitTwist.linear_right c
  isProdBraided := UnitTwist.isProdBraided_reverse c

/-- The endofunctor of a pointed category that applies an automorphism to the degrees. -/
def relabel (φ : H ≃+ H) :
    Pointed (Pointed.trivialBichar H R) ⥤ Pointed (Pointed.trivialBichar H R) where
  obj U := ⟨φ U.deg⟩
  map {U V} f := ⟨Pointed.scalar f, fun h => Pointed.scalar_eq_zero f fun h' => h (congrArg φ h')⟩

/-- Relabelling degrees by an automorphism is monoidal, with identity tensorators. -/
@[instance_reducible]
def relabelMonoidal (φ : H ≃+ H) : (relabel (R := R) φ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Pointed.isoOfUnit 1 (map_zero φ).symm
      μIso := fun U V => Pointed.isoOfUnit 1 (map_add φ U.deg V.deg).symm
      μIso_hom_natural_left := fun f W => Pointed.hom_ext (by
        change Pointed.scalar f * 1 = 1 * Pointed.scalar f
        rw [mul_one, one_mul])
      μIso_hom_natural_right := fun W f => Pointed.hom_ext (by
        change Pointed.scalar f * 1 = 1 * Pointed.scalar f
        rw [mul_one, one_mul])
      associativity := fun U V W => Pointed.hom_ext (by
        change (1 : R) * (1 * 1) = 1 * (1 * 1)
        rfl)
      left_unitality := fun U => Pointed.hom_ext (by
        change (1 : R) = 1 * (1 * 1)
        rw [one_mul, one_mul])
      right_unitality := fun U => Pointed.hom_ext (by
        change (1 : R) = 1 * (1 * 1)
        rw [one_mul, one_mul]) }

/-- A pairing composed with an automorphism of its second argument. -/
def pairingComp (c : UnitTwist.Pairing G H R) (φ : H ≃+ H) : UnitTwist.Pairing G H R where
  toFun x u := c.toFun x (φ u)
  map_add_left x y u := c.map_add_left x y (φ u)
  map_add_right x u v := by rw [map_add, c.map_add_right]

/-- Example. Twisting by a pairing and by its composite with an automorphism of the degrees of
the carrier give equivalent bimodules: the equivalence relabels the degrees. -/
theorem isEquivalent_relabel (c : UnitTwist.Pairing G H R) (φ : H ≃+ H) :
    CentralBimodule.IsEquivalent (twistedUnit (pairingComp c φ)) (twistedUnit c) := by
  let P := twistedUnit (pairingComp c φ)
  let Q := twistedUnit c
  let F : P.carrier ⥤ Q.carrier := relabel φ
  let _ : F.Monoidal := relabelMonoidal φ
  have : F.Additive := ⟨fun {_ _ _ _} => Pointed.hom_ext (by rfl)⟩
  have : F.Linear R := ⟨fun _ _ => Pointed.hom_ext (by rfl)⟩
  have hE : F.IsEquivalence :=
    (CategoryTheory.Equivalence.mk (relabel (R := R) φ) (relabel φ.symm)
      (NatIso.ofComponents (fun U => Pointed.isoOfUnit 1 (φ.symm_apply_apply U.deg).symm)
        (fun f => Pointed.hom_ext (by change Pointed.scalar f * 1 = 1 * Pointed.scalar f; rw [mul_one, one_mul])))
      (NatIso.ofComponents (fun U => Pointed.isoOfUnit 1 (φ.apply_symm_apply U.deg))
        (fun f => Pointed.hom_ext (by change Pointed.scalar f * 1 = 1 * Pointed.scalar f; rw [mul_one, one_mul])))).isEquivalence_functor
  refine ⟨F, inferInstance, IsTensorFunctor.of_isEquivalence F, hE,
    NatIso.ofComponents (fun x => Pointed.isoOfUnit 1 (map_zero φ)) (fun f => Pointed.hom_ext (by
      change (Pointed.scalar f.1 * Pointed.scalar f.2) * 1 =
        1 * (Pointed.scalar f.1 * Pointed.scalar f.2)
      rw [mul_one, one_mul])), ⟨Pointed.hom_ext (by
        change (((1 : R) * 1) * 1) * 1 = 1 * 1
        simp), fun x y => Pointed.hom_ext (by
        change (((1 : R) * 1) * 1) * 1 = 1 * 1 * (1 * 1)
        simp)⟩, fun x U => Pointed.hom_ext (by
        change (1 : R) * (c.toFun x.2.deg (φ U.deg) : R) =
          1 * ((c.toFun x.2.deg (φ U.deg) : R) * (1 * 1))
        simp)⟩

/-- Example. Equivalence is coarser than equality: on `ℤ/3` over `ℤ/7`, twisting by the pairing
`2 ^ (x y)` and by its inverse are equivalent although the pairings differ. -/
theorem isEquivalent_neg_and_ne :
    ∃ _ : Fact (Nat.Prime 7), ∃ c d : UnitTwist.Pairing (ZMod 3) (ZMod 3) (ZMod 7),
      c.toFun 1 1 ≠ d.toFun 1 1 ∧ CentralBimodule.IsEquivalent (twistedUnit c) (twistedUnit d) := by
  let b : UnitTwist.Pairing (ZMod 3) (ZMod 3) (ZMod 7) :=
    ⟨Pointed.bicharThree.toFun, Pointed.bicharThree.map_add_left,
      Pointed.bicharThree.map_add_right⟩
  have : Fact (Nat.Prime 7) := Pointed.fact_prime_seven
  refine ⟨this, pairingComp b (AddEquiv.neg (ZMod 3)), b, ?_, isEquivalent_relabel b _⟩
  change Pointed.bicharThree.toFun 1 (-1) ≠ Pointed.bicharThree.toFun 1 1
  decide +revert

/-- Non-example. A pairing that is not trivial gives a bimodule that is not equivalent to the
untwisted one with the same carrier and the same underlying functor. -/
theorem not_isEquivalent_twistedUnit {c : UnitTwist.Pairing G H R} {x : G} {u : H}
    (hx : c.toFun x u ≠ 1) :
    ¬ CentralBimodule.IsEquivalent (twistedUnit (UnitTwist.Pairing.one G H R)) (twistedUnit c) := by
  intro h
  obtain ⟨i⟩ := nonempty_iso_of_isEquivalent h (⟨0⟩, ⟨x⟩) (⟨0⟩, ⟨0⟩) (Iso.refl _)
  have hc := congrArg Pointed.scalar (DrinfeldCenter.halfBraiding_comm i.hom ⟨u⟩)
  have hne : Pointed.scalar
      ((DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map i.hom) ≠ 0 := fun h0 => by
    have h1 : Pointed.scalar
        ((DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map i.hom) *
        Pointed.scalar ((DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map i.inv) =
        (1 : R) := congrArg Pointed.scalar
      (congrArg (DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map i.hom_inv_id)
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc' : Pointed.scalar
      ((DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map i.hom) * (c.toFun 0 u : R) =
      (c.toFun x u : R) * Pointed.scalar
        ((DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map i.hom) := hc
  rw [c.zero_left, Units.val_one, mul_one] at hc'
  exact hx (Units.ext ((mul_eq_right₀ hne).mp hc'.symm))

/-- Non-example. Bimodules over the same categories with carriers of different size are not
equivalent. -/
theorem not_isEquivalent_carrier :
    ¬ ∃ _ : Fact (Nat.Prime 7), CentralBimodule.IsEquivalent
      (twistedUnit (UnitTwist.Pairing.one PUnit PUnit (ZMod 7)))
      (twistedUnit (UnitTwist.Pairing.one PUnit (ZMod 3) (ZMod 7))) := by
  rintro ⟨_, h⟩
  obtain ⟨i⟩ := nonempty_iso_carrier_of_isEquivalent h
    (fun U V => ⟨Pointed.isoOfUnit 1 rfl⟩) ⟨(0 : ZMod 3)⟩ ⟨1⟩
  have h01 : (0 : ZMod 3) = 1 := Pointed.deg_eq_of_iso i
  exact absurd h01 (by decide)

/-- Example. The untwisted unit functor with its tensorator rescaled by a symmetric pairing. -/
def twistedTensorator (σ : UnitTwist.Pairing G G R) (hσ : ∀ x y, σ.toFun x y = σ.toFun y x) :
    CentralBimodule.{0, 0, 0} R (Pointed (Pointed.trivialBichar G R))
      (Pointed (Pointed.trivialBichar G R)) where
  carrier := pointedCat (Pointed.trivialBichar H R)
  functor := UnitTwist.functor (UnitTwist.Pairing.one G H R)
  monoidal := UnitTwist.monoidalTwist _ σ
  preservesFiniteColimits_left b :=
    haveI := UnitTwist.linear_left (UnitTwist.Pairing.one G H R) b
    Pointed.preservesFiniteColimits _
  preservesFiniteColimits_right a :=
    haveI := UnitTwist.linear_right (UnitTwist.Pairing.one G H R) a
    Pointed.preservesFiniteColimits _
  additive_left := UnitTwist.additive_left _
  linear_left := UnitTwist.linear_left _
  additive_right := UnitTwist.additive_right _
  linear_right := UnitTwist.linear_right _
  isProdBraided := UnitTwist.isProdBraided_monoidalTwist _ σ hσ

/-- Non-example. Rescaling the tensorator by a pairing whose value at an element of order two
is no square changes the class: an equivalence respects the monoidal structures. -/
theorem not_isEquivalent_twistedTensorator (σ : UnitTwist.Pairing G G R)
    (hσ : ∀ x y, σ.toFun x y = σ.toFun y x) {a : G} (ha : a + a = 0)
    (hsq : ∀ t : R, t * t ≠ (σ.toFun a a : R)) :
    ¬ CentralBimodule.IsEquivalent (twistedUnit (UnitTwist.Pairing.one G H R))
      (twistedTensorator (H := H) σ hσ) := by
  rintro ⟨F, hF, -, -, e, he, -⟩
  let P := twistedUnit (UnitTwist.Pairing.one G H R)
  let Q := twistedTensorator (H := H) σ hσ
  let lam : G → R := fun x => Pointed.scalar (e.hom.app (⟨0⟩, ⟨x⟩))
  let m : R := Pointed.scalar (μ (P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ F)
    (⟨0⟩, ⟨0⟩) (⟨0⟩, ⟨0⟩))
  have hu := congrArg Pointed.scalar he.unit
  have hunit : Pointed.scalar (ε (P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ F)) * lam 0 =
      1 * 1 := hu
  have htens : ∀ x y : G, m * lam (x + y) = lam x * lam y * ((σ.toFun x y : R) * 1 * 1) := by
    intro x y
    have h := congrArg Pointed.scalar (he.tensor (⟨0⟩, ⟨x⟩) (⟨0⟩, ⟨y⟩))
    have hl : Pointed.scalar (e.hom.app (⟨0 + 0⟩, ⟨x + y⟩)) = lam (x + y) := by rw [add_zero]
    rw [← hl]
    have hμ : Pointed.scalar (μ (P.functor ⋙ DrinfeldCenter.forget P.carrier ⋙ F)
        (⟨0⟩, ⟨x⟩) (⟨0⟩, ⟨y⟩)) = m := rfl
    rw [← hμ]
    refine (Pointed.scalar_comp _ _).symm.trans (h.trans ?_)
    refine (Pointed.scalar_comp (b := Pointed.trivialBichar H R) _ _).trans ?_
    refine (congrArg (· * _) (Pointed.scalar_tensorHom (b := Pointed.trivialBichar H R) _ _)).trans ?_
    change lam x * lam y * (1 * ((σ.toFun x y : R) * 1)) = lam x * lam y * ((σ.toFun x y : R) * 1 * 1)
    ring
  have h0 := htens 0 0
  have h1 := htens a a
  have hl0 : lam 0 ≠ 0 := fun h => by
    rw [h, mul_zero, one_mul] at hunit
    exact zero_ne_one hunit
  rw [add_zero, σ.zero_left, Units.val_one] at h0
  rw [ha, mul_one, mul_one] at h1
  rw [mul_one, mul_one, mul_one] at h0
  have hm : m = lam 0 := mul_right_cancel₀ hl0 h0
  rw [hm] at h1
  have hla : lam a ≠ 0 := fun h => by
    rw [h, mul_zero, zero_mul] at h1
    exact hl0 (mul_self_eq_zero.mp h1)
  apply hsq (lam 0 / lam a)
  field_simp
  linear_combination h1

/-- Non-example. For the sign `(-1) ^ (x y)` of `ℤ/2` in `ℤ/7` the two bimodules, which differ
only in the tensorator, are not equivalent. -/
theorem not_isEquivalent_signTensorator :
    ¬ ∃ _ : Fact (Nat.Prime 7), CentralBimodule.IsEquivalent
      ({ carrier := { carrier := Pointed (Pointed.trivialBichar PUnit (ZMod 7)) }
         functor := UnitTwist.functor (UnitTwist.Pairing.one (ZMod 2) PUnit (ZMod 7))
         monoidal := UnitTwist.monoidal _
         preservesFiniteColimits_left := fun b =>
           haveI := UnitTwist.linear_left (UnitTwist.Pairing.one (ZMod 2) PUnit (ZMod 7)) b
           Pointed.preservesFiniteColimits _
         preservesFiniteColimits_right := fun a =>
           haveI := UnitTwist.linear_right (UnitTwist.Pairing.one (ZMod 2) PUnit (ZMod 7)) a
           Pointed.preservesFiniteColimits _
         additive_left := UnitTwist.additive_left _
         linear_left := UnitTwist.linear_left _
         additive_right := UnitTwist.additive_right _
         linear_right := UnitTwist.linear_right _
         isProdBraided := UnitTwist.isProdBraided_reverse _ } :
        CentralBimodule.{0, 0, 0} (ZMod 7) (Pointed (Pointed.trivialBichar (ZMod 2) (ZMod 7)))
          (Pointed (Pointed.trivialBichar (ZMod 2) (ZMod 7))))
      { carrier := { carrier := Pointed (Pointed.trivialBichar PUnit (ZMod 7)) }
        functor := UnitTwist.functor (UnitTwist.Pairing.one (ZMod 2) PUnit (ZMod 7))
        monoidal := UnitTwist.monoidalTwist _ UnitTwist.signPairing
        preservesFiniteColimits_left := fun b =>
          haveI := UnitTwist.linear_left (UnitTwist.Pairing.one (ZMod 2) PUnit (ZMod 7)) b
          Pointed.preservesFiniteColimits _
        preservesFiniteColimits_right := fun a =>
          haveI := UnitTwist.linear_right (UnitTwist.Pairing.one (ZMod 2) PUnit (ZMod 7)) a
          Pointed.preservesFiniteColimits _
        additive_left := UnitTwist.additive_left _
        linear_left := UnitTwist.linear_left _
        additive_right := UnitTwist.additive_right _
        linear_right := UnitTwist.linear_right _
        isProdBraided := UnitTwist.isProdBraided_monoidalTwist _ _ UnitTwist.signPairing_symm } := by
  rintro ⟨_, h⟩
  exact not_isEquivalent_twistedTensorator UnitTwist.signPairing UnitTwist.signPairing_symm
    (a := 1) rfl UnitTwist.signPairing_nonsquare h

/-- Property. The centre of the carrier of a closed bimodule has an object with zero identity. -/
theorem exists_id_eq_zero_of_isClosed {k : Type w} [Field k] {A : Type (max u v)}
    [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [BraidedCategory A]
    {B : Type (max u v)} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] {P : CentralBimodule.{w, v, u} k A B}
    (hP : CentralBimodule.IsClosed P) :
    ∃ Z : DrinfeldCenter P.carrier, 𝟙 Z = 0 := by
  obtain ⟨a, ha⟩ := hP.abelian
  let _ := a
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := DrinfeldCenter P.carrier)
  exact ⟨Z, hZ.eq_of_src _ _⟩

/-- Non-example. The twisted unit bimodules are not closed: the centre of a pointed category
has no zero object. -/
theorem not_isClosed_twistedUnit (c : UnitTwist.Pairing G H R) :
    ¬ CentralBimodule.IsClosed (twistedUnit c) := by
  intro h
  obtain ⟨Z, hZ⟩ := exists_id_eq_zero_of_isClosed h
  exact Pointed.id_ne_zero ((DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).obj Z)
    ((congrArg (DrinfeldCenter.forget (Pointed (Pointed.trivialBichar H R))).map hZ).trans rfl)

end Models

section Closed

open groupCohomology VecG

/-- The centre of an abelian rigid category, with the given addition, is abelian. -/
theorem exists_abelian_center (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] {a : Abelian C}
    (ha : a.toPreadditive = ‹Preadditive C›) :
    ∃ a' : Abelian (DrinfeldCenter C),
      a'.toPreadditive = (inferInstance : Preadditive (DrinfeldCenter C)) := by
  subst ha
  exact (DrinfeldCenter.exists_abelian_and_exact_forget C).1

/-- The semion category as a linear monoidal category. -/
abbrev semionCat :=
  ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) } : LinearMonoidalCat.{0} ℂ)

/-- Example. The semion category with its reversed braiding is a closed monoidal bimodule over
itself: its centre is the product of the semion category and its reverse. -/
theorem isClosed_identity_semion :
    letI : BraidedCategory semionCat.carrier := reverseBraiding semionCat.carrier
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion ℂ (C := semionCat.carrier)
    CentralBimodule.IsClosed (CentralBimodule.identity semionCat) :=
  CentralBimodule.isClosed_identity_of_isModular semionCat (by
    rw [pivotalTwist_eq_twist]
    exact isModular_semion)

/-- Non-example. Super vector spaces, a symmetric fusion category, are not closed as a bimodule
over themselves: the odd line is sent to isomorphic objects from the two factors. -/
theorem not_isClosed_identity_sVec (k : Type) [Field k] [IsAlgClosed k] :
    letI : BraidedCategory (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) :=
      reverseBraiding _
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion k
      (C := VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))
    ¬ CentralBimodule.IsClosed (CentralBimodule.identity
      ({ carrier := VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) } :
        LinearMonoidalCat.{0} k)) :=
  CentralBimodule.not_isClosed_identity_of_mugerCenter
    ({ carrier := VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) } :
      LinearMonoidalCat.{0} k)
    (X := single k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)) (Multiplicative.ofAdd 1))
    (by rw [mugerCenter_sVec]; trivial) (id_single_ne_zero _)
    (subsingleton_hom_single_unit (g := Multiplicative.ofAdd (1 : ZMod 2)) (by decide))
    id_tensorUnit_ne_zero

/-- Non-example. An abelian centre does not make a bimodule closed: super vector spaces over
themselves have abelian centre and a functor that is no equivalence with it. -/
theorem not_forall_isClosed_of_abelian :
    ¬ ∀ (A : Type 1) [Category.{0} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
      [BraidedCategory A] (P : CentralBimodule.{0, 0, 1} ℂ A A),
      (∃ a : Abelian (DrinfeldCenter P.carrier),
        a.toPreadditive = (inferInstance : Preadditive (DrinfeldCenter P.carrier))) →
      CentralBimodule.IsClosed P := by
  intro h
  let C := VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
  let _ : BraidedCategory C := reverseBraiding _
  have := preservesFiniteColimits_tensorLeft_of_isFusion ℂ (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := ℂ) (C := C)
  let _ := a
  refine not_isClosed_identity_sVec ℂ (h C (CentralBimodule.identity
    ({ carrier := C } : LinearMonoidalCat.{0} ℂ)) ?_)
  exact exists_abelian_center C ha

end Closed

end

end TensorCat.CentralBimoduleSanity
