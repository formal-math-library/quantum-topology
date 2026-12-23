/-
Tests for the braiding of an equivariantization induced by a crossed braiding.
-/
import Canon.TensorCat.Gauging.EquivariantBraiding
import Canon.TensorCat.GCrossed.Sanity
import Canon.Lemmas.TensorCat.GCrossed.SelfGraded
import Canon.Lemmas.TensorCat.EquivariantTrivial
import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.Lemmas.TensorCat.Gauging.EquivariantBraiding
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Mathlib.Data.Rat.Init

/-!
# Tests for induced braidings of equivariantizations

* Every braided `G`-crossed structure induces exactly one braiding. It is induced exactly when,
  for each decomposition of `X` into homogeneous parts, it is the sum over the parts of the
  crossed braiding followed by the structure isomorphism of `Y`.
* For a braided category with the trivial action and everything in degree `1`, the
  equivariantization has an induced braiding, and it is the braiding of the category.
* On the pointed category of a commutative group graded by itself, with the trivial action and
  scalars `1`, an induced braiding exists and braids `X` of label `a` with `Y` by the scalar by
  which `a` acts on `Y`; the braiding with all scalars `1` and the reversed braiding are
  braidings of the equivariantization that are not induced.
* On graded vector spaces of a group with conjugation, which is not trivial for the symmetric
  group on three letters, an induced braiding sends `a ⊗ c` to `a c a⁻¹ ⊗ a`.
* An induced braiding restricts to the symmetric braiding of the representations.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

namespace BraidedGCrossed

section Unique

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- Two braidings induced by the same crossed structure are equal. -/
theorem IsEquivariantBraiding.unique {S : BraidedGCrossed k G C}
    {b b' : BraidedCategory (Equivariant S.action)} (hb : S.IsEquivariantBraiding b)
    (hb' : S.IsEquivariantBraiding b') (X Y : Equivariant S.action) :
    b.braiding X Y = b'.braiding X Y := by
  have := S.grading.monoidalPreadditive
  obtain ⟨n, g, W, bc, hW, ⟨hbc⟩, ⟨e⟩⟩ := S.grading.exists_decomposition X.obj
  refine Iso.ext (Equivariant.hom_ext ?_)
  have key : ∀ f f' : X.obj ⊗ Y.obj ⟶ Y.obj ⊗ X.obj,
      (∀ i, (bc.ι i ≫ e.inv) ▷ Y.obj ≫ f = (bc.ι i ≫ e.inv) ▷ Y.obj ≫ f') → f = f' := by
    intro f f' h
    have h1 : (bc.ι · ≫ e.inv) = fun i => bc.ι i ≫ e.inv := rfl
    have h2 : e.inv ▷ Y.obj ≫ f = e.inv ▷ Y.obj ≫ f' := by
      rw [← Category.id_comp (e.inv ▷ Y.obj ≫ f), ← Category.id_comp (e.inv ▷ Y.obj ≫ f'),
        ← id_whiskerRight, ← IsBilimit.total hbc, sum_whiskerRight, Preadditive.sum_comp,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := h i
      simp only [comp_whiskerRight, Category.assoc] at this ⊢
      rw [this]
    exact (cancel_epi (e.inv ▷ Y.obj)).1 h2
  exact key _ _ fun i => (hb X Y (g i) (W i) (hW i) (bc.ι i ≫ e.inv)).trans
    (hb' X Y (g i) (W i) (hW i) (bc.ι i ≫ e.inv)).symm

/-- Every braided `G`-crossed category, with objects of mixed degrees as well, has an induced
braiding. -/
theorem exists_isEquivariantBraiding (S : BraidedGCrossed k G C) :
    ∃ b : BraidedCategory (Equivariant S.action), S.IsEquivariantBraiding b :=
  ⟨S.equivariantBraidedCategory, fun X Y _ _ hW j =>
    S.whiskerRight_comp_equivariantBraiding X Y hW j⟩

/-- A braiding is induced exactly when, for every decomposition of `X` into homogeneous parts
`X_i` of degrees `g_i`, it is the sum of the composites `(v_{g_i} ⊗ id) ∘ c_{X_i,Y}`. -/
theorem isEquivariantBraiding_iff_sum (S : BraidedGCrossed k G C)
    (b : BraidedCategory (Equivariant S.action)) :
    S.IsEquivariantBraiding b ↔
      ∀ (X Y : Equivariant S.action) (n : ℕ) (g : Fin n → G) (W : Fin n → C) (bc : Bicone W)
        (_ : bc.IsBilimit) (hW : ∀ i, S.grading.component (g i) (W i)) (e : X.obj ≅ bc.pt),
        (b.braiding X Y).hom.1 = ∑ i, (e.hom ≫ bc.π i) ▷ Y.obj ≫
          (S.braiding (g i) (W i) (hW i) Y.obj).hom ≫ (Y.u (g i)).hom ▷ W i ≫
            Y.obj ◁ (bc.ι i ≫ e.inv) := by
  have := S.grading.monoidalPreadditive
  have h0 : ∀ b' : BraidedCategory (Equivariant S.action), S.IsEquivariantBraiding b' →
      ∀ (X Y : Equivariant S.action) (n : ℕ) (g : Fin n → G) (W : Fin n → C) (bc : Bicone W)
        (_ : bc.IsBilimit) (hW : ∀ i, S.grading.component (g i) (W i)) (e : X.obj ≅ bc.pt),
        (b'.braiding X Y).hom.1 = ∑ i, (e.hom ≫ bc.π i) ▷ Y.obj ≫
          (S.braiding (g i) (W i) (hW i) Y.obj).hom ≫ (Y.u (g i)).hom ▷ W i ≫
            Y.obj ◁ (bc.ι i ≫ e.inv) := by
    intro b' hb' X Y n g W bc hbc hW e
    have h1 : ∑ i, (e.hom ≫ bc.π i) ≫ bc.ι i ≫ e.inv = 𝟙 X.obj := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (bc.π _), ← Preadditive.sum_comp, IsBilimit.total hbc]
      simp
    have h2 : (b'.braiding X Y).hom.1 = (𝟙 X.obj) ▷ Y.obj ≫ (b'.braiding X Y).hom.1 :=
      ((congrArg (· ≫ (b'.braiding X Y).hom.1) (id_whiskerRight X.obj Y.obj)).trans
        (Category.id_comp _)).symm
    rw [h2, ← h1, sum_whiskerRight]
    refine (Preadditive.sum_comp _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comp_whiskerRight, Category.assoc,
      hb' X Y (g i) (W i) (hW i) (bc.ι i ≫ e.inv)]
  refine ⟨h0 b, fun h X Y g W hW j => ?_⟩
  obtain ⟨n, g', W', bc, hW', ⟨hbc⟩, ⟨e⟩⟩ := S.grading.exists_decomposition X.obj
  obtain ⟨b₀, hb₀⟩ := exists_isEquivariantBraiding S
  rw [h X Y n g' W' bc hbc hW' e, ← h0 b₀ hb₀ X Y n g' W' bc hbc hW' e]
  exact hb₀ X Y g W hW j

end Unique

section Trivial

variable (k : Type w) [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] (γ : Grading G C)
  (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X)

/-- In a grading with everything in degree `1`, with the trivial action, a braiding of the
equivariant objects is induced exactly when it is the braiding of the category on underlying
objects. -/
theorem isEquivariantBraiding_ofBraided_iff (h1 : ∀ X : C, γ.component 1 X)
    (b : BraidedCategory (Equivariant (ofBraided k γ hγ).action)) :
    (ofBraided k γ hγ).IsEquivariantBraiding b ↔
      ∀ X Y, (b.braiding X Y).hom.1 = (β_ X.obj Y.obj).hom := by
  have := γ.monoidalPreadditive
  constructor
  · intro hb X Y
    have h := hb X Y 1 X.obj (h1 X.obj) (𝟙 X.obj)
    have hu : (Y.u 1).hom = 𝟙 Y.obj := Equivariant.trivial_u_one Y
    rw [hu] at h
    simp only [id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id] at h
    refine h.trans ?_
    change (β_ X.obj Y.obj).hom ≫ 𝟙 Y.obj ▷ X.obj ≫ 𝟙 _ = _
    simp
  · intro hb X Y g W hW j
    rw [hb X Y, BraidedCategory.braiding_naturality_left]
    change _ = (β_ W Y.obj).hom ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j
    by_cases hg : g = 1
    · subst hg
      have hu : (Y.u 1).hom = 𝟙 Y.obj := Equivariant.trivial_u_one Y
      rw [hu]
      change _ = (β_ W Y.obj).hom ≫ 𝟙 Y.obj ▷ W ≫ Y.obj ◁ j
      simp
    · have hj : j = 0 := γ.eq_zero_of_ne hg hW (h1 X.obj) j
      subst hj
      simp
      exact ((congrArg _ comp_zero).trans comp_zero).symm

/-- The braiding of a braided category, on the equivariant objects of the trivial action. -/
@[implicit_reducible]
def trivialEquivariantBraided (G : Type w') [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] :
    BraidedCategory (Equivariant (GroupAction.trivial G C)) where
  braiding X Y := Equivariant.isoMk (β_ X.obj Y.obj) (fun g => by
    change (β_ X.obj Y.obj).hom ≫
        (𝟙 (Y.obj ⊗ X.obj) ≫ ((Y.u g).hom ⊗ₘ (X.u g).hom)) =
      (𝟙 (X.obj ⊗ Y.obj) ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) ≫ (β_ X.obj Y.obj).hom
    rw [Category.id_comp, Category.id_comp]
    exact (BraidedCategory.braiding_naturality (C := C) (X.u g).hom (Y.u g).hom).symm)
  braiding_naturality_right X {_ _} f :=
    Equivariant.hom_ext (BraidedCategory.braiding_naturality_right X.obj f.1)
  braiding_naturality_left {_ _} f Z :=
    Equivariant.hom_ext (BraidedCategory.braiding_naturality_left f.1 Z.obj)
  hexagon_forward X Y Z :=
    Equivariant.hom_ext (BraidedCategory.hexagon_forward X.obj Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    Equivariant.hom_ext (BraidedCategory.hexagon_reverse X.obj Y.obj Z.obj)

/-- A braided category with everything in degree `1` has an induced braiding on its equivariant
objects, and it is braided by the braiding of the category. -/
theorem exists_isEquivariantBraiding_ofBraided (h1 : ∀ X : C, γ.component 1 X) :
    ∃ b : BraidedCategory (Equivariant (ofBraided k γ hγ).action),
      (ofBraided k γ hγ).IsEquivariantBraiding b ∧
        ∀ X Y, (b.braiding X Y).hom.1 = (β_ X.obj Y.obj).hom :=
  ⟨trivialEquivariantBraided G C,
    (isEquivariantBraiding_ofBraided_iff k γ hγ h1 _).2 (fun _ _ => rfl), fun _ _ => rfl⟩

end Trivial

section Pointed

open SelfGraded

variable {k : Type w} [Field k] {G : Type u} [CommGroup G]

/-- An induced braiding braids `X` with `Y` by the scalar by which the label of `X` acts on
`Y`. -/
theorem isEquivariantBraiding_selfGraded_val
    {b : BraidedCategory (Equivariant (selfGraded k G).action)}
    (hb : (selfGraded k G).IsEquivariantBraiding b) (X Y : Equivariant (selfGraded k G).action) :
    (b.braiding X Y).hom.1.1 = (Y.u X.obj.as).hom.1 := by
  have h := congrArg Subtype.val (hb X Y X.obj.as X.obj rfl (𝟙 X.obj))
  change (1 : k) * (b.braiding X Y).hom.1.1 =
    (1 : k) * ((Y.u X.obj.as).hom.1 * (1 : k)) at h
  simpa using h

/-- An induced braiding braids the object of label `a` with a character `χ` by `χ a`. -/
theorem isEquivariantBraiding_ofLabel_ofChar
    {b : BraidedCategory (Equivariant (selfGraded k G).action)}
    (hb : (selfGraded k G).IsEquivariantBraiding b) (a : G) (χ : G →* kˣ) :
    (b.braiding (ofLabel a) (ofChar χ)).hom.1.1 = (χ a : k) :=
  (isEquivariantBraiding_selfGraded_val hb _ _).trans rfl

/-- An induced braiding braids a character `χ` with the object of label `a` by `1`. -/
theorem isEquivariantBraiding_ofChar_ofLabel
    {b : BraidedCategory (Equivariant (selfGraded k G).action)}
    (hb : (selfGraded k G).IsEquivariantBraiding b) (a : G) (χ : G →* kˣ) :
    (b.braiding (ofChar χ) (ofLabel a)).hom.1.1 = 1 :=
  (isEquivariantBraiding_selfGraded_val hb _ _).trans rfl

/-- The braiding with all scalars `1` is not induced when the group has a character that is
not trivial. -/
theorem not_isEquivariantBraiding_plain (χ : G →* kˣ) (a : G) (ha : χ a ≠ 1) :
    ¬ (selfGraded k G).IsEquivariantBraiding plainBraided := fun hb =>
  ha (Units.ext (isEquivariantBraiding_ofLabel_ofChar hb a χ).symm)

/-- For the group with two elements over the rationals the braiding with all scalars `1` is a
braiding of the equivariantization that is not induced. -/
theorem exists_not_isEquivariantBraiding :
    ∃ b : BraidedCategory (Equivariant (selfGraded ℚ ℚˣ).action),
      ¬ (selfGraded ℚ ℚˣ).IsEquivariantBraiding b :=
  ⟨plainBraided, not_isEquivariantBraiding_plain (MonoidHom.id _) (-1) (by
    intro h
    have := congrArg Units.val h
    norm_num at this)⟩

/-- The self-graded pointed category has an induced braiding. -/
theorem exists_isEquivariantBraiding_selfGraded :
    ∃ b : BraidedCategory (Equivariant (selfGraded k G).action),
      (selfGraded k G).IsEquivariantBraiding b := by
  refine ⟨actingBraided, fun X Y g W hW j => PointedSkel.hom_ext ?_⟩
  have hWg : W.as = g := hW
  change j.1 * (Y.u X.obj.as).hom.1 = (1 : k) * ((Y.u g).hom.1 * j.1)
  by_cases h : W.as = X.obj.as
  · rw [← h, hWg]; simp [selfGraded, PointedSkel.crossed]; ring
  · rw [j.2 h]; simp

/-- The reversed braiding is not induced when the group has a character that is not trivial. -/
theorem not_isEquivariantBraiding_reversed (χ : G →* kˣ) (a : G) (ha : χ a ≠ 1) :
    ¬ (selfGraded k G).IsEquivariantBraiding reversedBraided := fun hb => by
  have h := isEquivariantBraiding_ofLabel_ofChar hb a χ
  change (((1 : kˣ) : k))⁻¹ = (χ a : k) at h
  rw [Units.val_one, inv_one] at h
  exact ha (Units.ext h.symm)

end Pointed

noncomputable section Conjugation

open VecG groupCohomology

variable (k : Type) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- The group, graded by itself. -/
abbrev allDegrees : VecG k (1 : mulCocycles₃ G kˣ) := Obj.of k _ G id

/-- Conjugation by `g` carries the degrees of the conjugate object to those of the object. -/
theorem degPreserving_conj (g : G) :
    Obj.DegPreserving (conjObj g (allDegrees k G)) (allDegrees k G) (MulAut.conj g).toEquiv :=
  fun _ => rfl

/-- The group graded by itself, permuted by conjugation. -/
def conjugationObject :
    Equivariant (BraidedGCrossedFusion.vecGObj k G).crossed.action where
  obj := allDegrees k G
  u g := monoIso (X := conjObj g (allDegrees k G)) (Y := allDegrees k G)
    (MulAut.conj g).toEquiv (degPreserving_conj k G g) (fun _ => 1)
  comm g h := by
    let L := allDegrees k G
    change conjMap g (mono (X := conjObj h L) (Y := L) (MulAut.conj h).toEquiv
          (degPreserving_conj k G h) (fun _ => ((1 : kˣ) : k))) ≫
        mono (X := conjObj g L) (Y := L) (MulAut.conj g).toEquiv
          (degPreserving_conj k G g) (fun _ => ((1 : kˣ) : k)) =
      (conjCompApp g h L).hom ≫
        mono (X := conjObj (g * h) L) (Y := L) (MulAut.conj (g * h)).toEquiv
          (degPreserving_conj k G (g * h)) (fun _ => ((1 : kˣ) : k))
    erw [conjMap_mono, conjCompApp_hom]
    refine (mono_comp_mono ..).trans (Eq.trans ?_ (mono_comp_mono ..).symm)
    exact mono_congr (fun _ => by simp [mul_assoc]) (fun _ => by simp)

/-- The line of degree `a` inside the group graded by itself. -/
def lineIncl (a : G) : single k (1 : mulCocycles₃ G kˣ) a ⟶ allDegrees k G :=
  ofMat (Matrix.of fun _ i => if i = a then 1 else 0) fun _ _ h => if_neg fun e => h e.symm

/-- On graded vector spaces with conjugation an induced braiding sends `a ⊗ c` to
`a c a⁻¹ ⊗ a`. -/
theorem isEquivariantBraiding_conjugationObject
    {b : BraidedCategory (Equivariant (BraidedGCrossedFusion.vecGObj k G).crossed.action)}
    (hb : (BraidedGCrossedFusion.vecGObj k G).crossed.IsEquivariantBraiding b) (a c : G) :
    mat (b.braiding (conjugationObject k G) (conjugationObject k G)).hom.1 (a, c)
      (a * c * a⁻¹, a) = 1 := by
  let S := (BraidedGCrossedFusion.vecGObj k G).crossed
  let X := conjugationObject k G
  have hW : S.grading.component a (single k (1 : mulCocycles₃ G kˣ) a) := fun _ => rfl
  have h := hb X X a (single k _ a) hW (lineIncl k G a)
  change lineIncl k G a ▷ allDegrees k G ≫ (b.braiding X X).hom.1 =
    (crossedIso a (single k _ a) hW (allDegrees k G)).hom ≫
      mono (X := conjObj a (allDegrees k G)) (Y := allDegrees k G) (MulAut.conj a).toEquiv
        (degPreserving_conj k G a) (fun _ => ((1 : kˣ) : k)) ▷ single k _ a ≫
      allDegrees k G ◁ lineIncl k G a at h
  have h' := congrArg (fun f => mat f (PUnit.unit, c) (a * c * a⁻¹, a)) h
  erw [crossedIso_hom, mat_comp_apply, mat_mono_comp, mat_comp_apply] at h'
  simp only [one_mul] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · refine Eq.symm ((Finset.sum_eq_single (a, c) (fun q _ hq => ?_) fun hq =>
      absurd (Finset.mem_univ _) hq).trans ?_)
    · erw [mat_whiskerRight]
      dsimp only
      split_ifs with h2
      · exact mul_eq_zero_of_left (if_neg fun e => hq (Prod.ext e h2.symm)) _
      · exact zero_mul _
    · erw [mat_whiskerRight, if_pos rfl]
      exact (congrArg (· * _) (if_pos rfl)).trans (one_mul _)
  · refine (Finset.sum_eq_single (a * c * a⁻¹, PUnit.unit) (fun q _ hq => ?_) fun hq =>
      absurd (Finset.mem_univ _) hq).trans ?_
    · erw [mat_whiskerRight, if_pos rfl, mat_mono_apply, if_neg fun e => hq (Prod.ext e.symm rfl)]
      exact zero_mul _
    · erw [mat_whiskerRight, if_pos rfl, mat_mono_apply, if_pos rfl, mat_whiskerLeft, if_pos rfl]
      simp [lineIncl]
      exact if_pos rfl

/-- The conjugation action moves a degree as soon as the group is not commutative. -/
theorem exists_isEquivariantBraiding_conj_ne (a c : G) (hac : a * c ≠ c * a) :
    ∃ b : BraidedCategory (Equivariant (BraidedGCrossedFusion.vecGObj k G).crossed.action),
      (BraidedGCrossedFusion.vecGObj k G).crossed.IsEquivariantBraiding b ∧
        mat (b.braiding (conjugationObject k G) (conjugationObject k G)).hom.1 (a, c)
          (a * c * a⁻¹, a) = 1 ∧ a * c * a⁻¹ ≠ c := by
  let S := (BraidedGCrossedFusion.vecGObj k G).crossed
  refine ⟨S.equivariantBraidedCategory, ?_, ?_, fun e => hac (mul_inv_eq_iff_eq_mul.1 e)⟩
  · exact fun X Y _ _ hW j => S.whiskerRight_comp_equivariantBraiding X Y hW j
  · exact isEquivariantBraiding_conjugationObject k G
      (fun X Y _ _ hW j => S.whiskerRight_comp_equivariantBraiding X Y hW j) a c

/-- The symmetric group on three letters is an example with an action that is not trivial. -/
theorem exists_isEquivariantBraiding_conj_perm :
    ∃ (a c : Equiv.Perm (Fin 3)), a * c * a⁻¹ ≠ c ∧
      ∃ b : BraidedCategory (Equivariant
        (BraidedGCrossedFusion.vecGObj ℚ (Equiv.Perm (Fin 3))).crossed.action),
      mat (b.braiding (conjugationObject ℚ (Equiv.Perm (Fin 3)))
        (conjugationObject ℚ (Equiv.Perm (Fin 3)))).hom.1 (a, c) (a * c * a⁻¹, a) = 1 := by
  obtain ⟨b, -, hb, hne⟩ := exists_isEquivariantBraiding_conj_ne ℚ (Equiv.Perm (Fin 3))
    (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide)
  exact ⟨_, _, hne, b, hb⟩

end Conjugation

section Restriction

open Functor.LaxMonoidal

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteBiproducts C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- An induced braiding restricts to the symmetric braiding of the representations. -/
theorem IsEquivariantBraiding.repFunctor_braiding (S : BraidedGCrossed k G C)
    {b : BraidedCategory (Equivariant S.action)} (hb : S.IsEquivariantBraiding b)
    (V W : Rep.FinDim k G) :
    letI := Gauging.repFunctorMonoidal (k := k) S.action
    (μ (Gauging.repFunctor (k := k) S.action) V W) ≫
        (Gauging.repFunctor (k := k) S.action).map (β_ V W).hom =
      (b.braiding _ _).hom ≫ μ (Gauging.repFunctor (k := k) S.action) W V := by
  let := Gauging.repFunctorMonoidal (k := k) S.action
  rw [hb.unique (fun X Y _ _ hW j => S.whiskerRight_comp_equivariantBraiding X Y hW j)]
  exact Equivariant.hom_ext (repμIso_braiding S V W)

end Restriction

end BraidedGCrossed

end TensorCat
