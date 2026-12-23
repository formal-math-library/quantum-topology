/-
Tests for adjunctions of bimodules.
-/
import Canon.VonNeumann.BimoduleAdjunction
import Canon.Lemmas.FurtherNotions.VonNeumann.BimoduleAdjoints
import Canon.Lemmas.VonNeumann.AdjunctionStandard
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Adjunction
import Canon.Lemmas.VonNeumann.ScalarBimodule
import Canon.Lemmas.VonNeumann.TransposeBimodule.Adjunction
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Tests for adjunctions of bimodules

* The standard form is its own adjoint.
* Over scalars, `ℂⁿ` is dualizable, with adjoint `ℂⁿ`, and only finite-dimensional spaces are:
  the sequence space `ℓ²` is not.
* A right adjoint is also a left one.
* An adjoint of the zero bimodule is zero.
* The fusions, unitors, associators and whiskerings of both zigzags exist, and an adjunction
  satisfies the zigzag identities for every choice of them.
* Adjunctions of bimodules are those of Mathlib in the bicategory of bimodules.
* Two adjoints of a bimodule are isomorphic, and the unit determines the counit.
* Adjunctions compose, and the conjugates of adjoint bimodules are adjoint.
* Bimodules of finite index are dualizable.
-/

noncomputable section

namespace VonNeumannAlgebra.Bimodule.AdjunctionTests

universe u

open CategoryTheory
open scoped InnerProductSpace

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

section Choices

variable {X : Bimodule M N} {Y : Bimodule N M} {S : StandardForm M} {T : StandardForm N}

section Left

variable (XY : RelativeTensorProduct T X Y) (YX : RelativeTensorProduct S Y X)
  (r : XY.toBimodule ⟶ S.toBimodule) (s : T.toBimodule ⟶ YX.toBimodule)

/-- The zigzags on `X` of a unit `s` and a counit `r`, one for each choice of the fusions, unitors,
associator and whiskerings. -/
def leftZigzags : Set (X ⟶ X) :=
  {f | ∃ (XT : RelativeTensorProduct T X T.toBimodule)
      (X_YX : RelativeTensorProduct T X YX.toBimodule)
      (XY_X : RelativeTensorProduct S XY.toBimodule X)
      (SX : RelativeTensorProduct S S.toBimodule X)
      (ρ : XT.toBimodule ≅ X) (α : XY_X.toBimodule ≅ X_YX.toBimodule) (l : SX.toBimodule ≅ X)
      (Xs : XT.toBimodule ⟶ X_YX.toBimodule) (rX : XY_X.toBimodule ⟶ SX.toBimodule),
      IsRightUnitor XT ρ ∧ IsAssociator XY YX XY_X X_YX α ∧ IsLeftUnitor SX l ∧
        IsWhiskerLeft XT X_YX s Xs ∧ IsWhiskerRight XY_X SX r rX ∧
          ρ.inv ≫ Xs ≫ α.inv ≫ rX ≫ l.hom = f}

/-- The zigzags on `Y`, one for each choice of their structure maps. -/
def rightZigzags : Set (Y ⟶ Y) :=
  {f | ∃ (TY : RelativeTensorProduct T T.toBimodule Y)
      (YX_Y : RelativeTensorProduct T YX.toBimodule Y)
      (Y_XY : RelativeTensorProduct S Y XY.toBimodule)
      (YS : RelativeTensorProduct S Y S.toBimodule)
      (l : TY.toBimodule ≅ Y) (α : YX_Y.toBimodule ≅ Y_XY.toBimodule) (ρ : YS.toBimodule ≅ Y)
      (sY : TY.toBimodule ⟶ YX_Y.toBimodule) (Yr : Y_XY.toBimodule ⟶ YS.toBimodule),
      IsLeftUnitor TY l ∧ IsAssociator YX XY YX_Y Y_XY α ∧ IsRightUnitor YS ρ ∧
        IsWhiskerRight TY YX_Y s sY ∧ IsWhiskerLeft Y_XY YS r Yr ∧
          l.inv ≫ sY ≫ α.hom ≫ Yr ≫ ρ.hom = f}

/-- Every unit and counit have a zigzag on `X`. -/
theorem leftZigzags_nonempty : (leftZigzags XY YX r s).Nonempty := by
  obtain ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hs, hr⟩ := exists_coherence XY YX r s
  exact ⟨_, XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hs, hr, rfl⟩

/-- Every unit and counit have a zigzag on `Y`. -/
theorem rightZigzags_nonempty : (rightZigzags XY YX r s).Nonempty := by
  obtain ⟨YS, Y_XY, YX_Y, TY, ρ, α, l, Ys, sY, hρ, hα, hl, hr, hs⟩ :=
    exists_coherence YX XY (Hom.adjoint s) (Hom.adjoint r)
  have hr' := hr.adjoint
  have hs' := hs.adjoint
  rw [adjoint_adjoint_hom] at hr' hs'
  exact ⟨_, TY, YX_Y, Y_XY, YS, l, α, ρ, Hom.adjoint sY, Hom.adjoint Ys, hl, hα, hρ, hs', hr', rfl⟩

end Left

/-- All zigzags on `X` of an adjunction are the identity. -/
theorem leftZigzags_eq (a : Adjunction S T X Y) :
    leftZigzags (X := X) (Y := Y) a.fusion a.fusion' a.counit a.unit = {𝟙 X} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨leftZigzags_nonempty _ _ _ _, ?_⟩
  rintro _ ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hs, hr, rfl⟩
  exact a.triangle.zigzag_eq_id hρ hα hl hs hr

/-- All zigzags on `Y` of an adjunction are the identity. -/
theorem rightZigzags_eq (a : Adjunction S T X Y) :
    rightZigzags (X := X) (Y := Y) a.fusion a.fusion' a.counit a.unit = {𝟙 Y} := by
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨rightZigzags_nonempty _ _ _ _, ?_⟩
  rintro _ ⟨TY, YX_Y, Y_XY, YS, l, α, ρ, sY, Yr, hl, hα, hρ, hs, hr, rfl⟩
  have h := congrArg Hom.adjoint (a.triangle'.zigzag_eq_id hρ hα hl hr.adjoint hs.adjoint)
  have hα' : Hom.adjoint α.inv = α.hom := by
    rw [← adjoint_hom_eq_inv α hα.norm_map, adjoint_adjoint_hom]
  have hρ' : Hom.adjoint ρ.inv = ρ.hom := by
    rw [← adjoint_hom_eq_inv ρ hρ.norm_map, adjoint_adjoint_hom]
  simp only [adjoint_comp_hom, adjoint_id_hom, adjoint_adjoint_hom,
    adjoint_hom_eq_inv l hl.norm_map, hα', hρ', Category.assoc] at h
  exact h

end Choices

/-- Adjunctions of bimodules are the adjunctions of the bicategory of bimodules. With the unit
`L²N ⟶ Y ⊠ X`, `Y` is the left adjoint if composites are read from left to right, as in Mathlib, and
the right adjoint if they are read from right to left. -/
theorem nonempty_adjunction_iff {S : StandardForm M} {T : StandardForm N}
    (X : BimoduleBicategory.of S ⟶ BimoduleBicategory.of T)
    (Y : BimoduleBicategory.of T ⟶ BimoduleBicategory.of S) :
    Nonempty (Adjunction S T X Y) ↔ Nonempty (Bicategory.Adjunction Y X) :=
  FurtherNotions.nonempty_adjunction_iff X Y

/-- Two adjoints of a bimodule are isomorphic. -/
theorem nonempty_iso_of_adjunction {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y Y' : Bimodule N M} (a : Adjunction S T X Y) (b : Adjunction S T X Y') :
    Nonempty (Y ≅ Y') := by
  obtain ⟨a'⟩ := (nonempty_adjunction_iff (S := S) (T := T) X Y).1 ⟨a⟩
  obtain ⟨b'⟩ := (nonempty_adjunction_iff (S := S) (T := T) X Y').1 ⟨b⟩
  exact ⟨(Bicategory.conjugateIsoEquiv b' a').symm (Iso.refl _)⟩

/-- The unit of an adjunction determines its counit. -/
theorem counit_unique {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N M} (a : Adjunction S T X Y) (r : a.fusion.toBimodule ⟶ S.toBimodule)
    (h : IsLeftZigzag a.fusion a.fusion' r a.unit) : r = a.counit :=
  FurtherNotions.counit_unique a r h

/-- Adjunctions compose: `Y' ⊠ Y` is adjoint to `X ⊠ X'`. -/
theorem nonempty_adjunction_fusion {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {P : VonNeumannAlgebra L} {S : StandardForm M} {T : StandardForm N}
    {U : StandardForm P} {X : Bimodule M N} {Y : Bimodule N M} {X' : Bimodule N P}
    {Y' : Bimodule P N} (a : Adjunction S T X Y) (b : Adjunction T U X' Y')
    (F : RelativeTensorProduct T X X') (G : RelativeTensorProduct T Y' Y) :
    Nonempty (Adjunction S U F.toBimodule G.toBimodule) :=
  FurtherNotions.nonempty_adjunction_fusion a b F G

/-- The conjugates of adjoint bimodules are adjoint. -/
theorem nonempty_adjunction_conjugate {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N M} (a : Adjunction S T X Y) {i : X.space ≃ₗᵢ⋆[ℂ] X.space}
    (hi : ∀ v, i (i v) = v) {j : Y.space ≃ₗᵢ⋆[ℂ] Y.space} (hj : ∀ v, j (j v) = v) :
    Nonempty (Adjunction T S (X.conjugate i hi) (Y.conjugate j hj)) :=
  a.nonempty_conjugate hi hj

/-- A bimodule of finite index has an adjoint. Finite index means that the operators commuting with
the right action have a normal expectation `E` onto those of the left action such that a multiple
of `E` minus the identity is completely positive. -/
theorem exists_adjunction_of_expectation (S : StandardForm M) (T : StandardForm N)
    (X : Bimodule M N) {E : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space} {C : ℝ} (hC : 0 < C)
    (hE : Subfactor.IsExpectation X.leftImage X.rightCommutant E)
    (hEn : IsNormalMap fun a : X.rightCommutant.toStarSubalgebra => E a)
    (hb : ∀ (n : ℕ) (a : Fin n → X.space →L[ℂ] X.space), (∀ i, a i ∈ X.rightCommutant) →
      ∀ v : Fin n → X.space, ‖∑ i, a i (v i)‖ ^ 2 ≤
        C * (∑ i, ∑ j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ).re) :
    ∃ Y : Bimodule N M, Nonempty (Adjunction S T X Y) :=
  ⟨_, (IndexExpectation.mk E C hC hE hEn hb).nonempty_adjunction S T⟩

/-- The identity bimodule `L²M` is adjoint to itself. -/
theorem nonempty_adjunction_toBimodule (S : StandardForm M) :
    Nonempty (Adjunction S S S.toBimodule S.toBimodule) :=
  FurtherNotions.nonempty_adjunction_standard S

/-- The identity bimodule is dualizable. -/
theorem isDualizable_toBimodule (S : StandardForm M) : IsDualizable S.toBimodule :=
  ⟨S.toBimodule, S, S, nonempty_adjunction_toBimodule S⟩

/-- An adjunction gives one in the other direction, by the adjoint operators of counit and unit:
a right adjoint is also a left one, so the chain of adjoints alternates between the two. -/
theorem nonempty_adjunction_symm {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N M} (a : Adjunction S T X Y) : Nonempty (Adjunction T S Y X) := by
  refine ⟨.ofTriangle a.fusion' a.fusion (Hom.adjoint a.counit) (Hom.adjoint a.unit)
    a.triangle' ?_⟩
  have h : ∀ {P Q : Bimodule M M} (f : P ⟶ Q), Hom.adjoint (Hom.adjoint f) = f :=
    fun f => Hom.ext (ContinuousLinearMap.adjoint_adjoint _)
  have h' : ∀ {P Q : Bimodule N N} (f : P ⟶ Q), Hom.adjoint (Hom.adjoint f) = f :=
    fun f => Hom.ext (ContinuousLinearMap.adjoint_adjoint _)
  rw [h, h']
  exact a.triangle

/-- An adjoint of a bimodule is dualizable, with that bimodule as its adjoint. -/
theorem isDualizable_of_adjunction {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N M} (a : Adjunction S T X Y) : IsDualizable Y :=
  ⟨X, T, S, nonempty_adjunction_symm a⟩

/-- Dualizability does not depend on the standard forms. -/
theorem isDualizable_iff_forall [Nonempty (StandardForm M)] [Nonempty (StandardForm N)]
    (X : Bimodule M N) : IsDualizable X ↔ ∀ (S : StandardForm M) (T : StandardForm N),
      ∃ Y : Bimodule N M, Nonempty (Adjunction S T X Y) :=
  ⟨fun ⟨Y, _, _, ⟨a⟩⟩ S T => ⟨Y, a.nonempty_congrStandard S T⟩, fun h => by
    obtain ⟨S⟩ := ‹Nonempty (StandardForm M)›
    obtain ⟨T⟩ := ‹Nonempty (StandardForm N)›
    obtain ⟨Y, hY⟩ := h S T
    exact ⟨Y, S, T, hY⟩⟩

/-- Over scalars every bounded map of bimodules is an intertwiner. -/
theorem exists_hom_eq (hM : IsScalar M) (hN : IsScalar N) {X Y : Bimodule M N}
    (f : X.space →L[ℂ] Y.space) : ∃ g : X ⟶ Y, g.toCLM = f :=
  ⟨⟨f, fun x => by
      obtain ⟨c, rfl⟩ := hM x
      ext v
      simp, fun y => hN.commute_right Y f y⟩, rfl⟩

/-- The bound on the dimension of a dualizable bimodule over scalars. -/
theorem natCast_le_norm_mul_norm (hM : IsScalar M) (hN : IsScalar N) {S : StandardForm M}
    {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M} (a : Adjunction S T X Y)
    {u : S.space} (hu : ‖u‖ = 1) {v : T.space} (hv : ‖v‖ = 1) {n : ℕ} {e : Fin n → X.space}
    (he : Orthonormal ℂ e) :
    (n : ℝ) ≤ ‖ContinuousLinearMap.adjoint a.counit.toCLM u‖ * ‖a.unit.toCLM v‖ := by
  classical
  set r := ContinuousLinearMap.adjoint a.counit.toCLM u with hr
  let ξ : Fin n → T.boundedVectors X := fun i => hN.vector T X v (e i)
  have hξ : ∀ i, (ξ i : T.space →L[ℂ] X.space) v = e i := fun i => by
    simp [ξ, hv]
  let η : Fin n → Y.space := fun i => ContinuousLinearMap.adjoint (a.fusion.creation (ξ i)) r
  let W : Fin n → a.fusion'.toBimodule.space := fun i =>
    a.fusion'.tmul (hM.vector S Y u (η i)) (e i)
  have hW : ∀ i, ⟪W i, a.unit.toCLM v⟫_ℂ = 1 := fun i => by
    obtain ⟨Z, hZ, hZs⟩ := a.triangle (ξ i)
    have h : innerSL ℂ (W i) = innerSL ℂ (e i) ∘L Z := a.fusion'.ext_tmul fun η' x => by
      set c := ⟪u, a.counit.toCLM (a.fusion.tmul (ξ i) ((η' : S.space →L[ℂ] Y.space) u))⟫_ℂ
        with hc
      have hw : ∀ w, S.rep (c • 1) w =
          a.counit.toCLM (a.fusion.tmul (ξ i) ((η' : S.space →L[ℂ] Y.space) w)) := fun w => by
        conv_rhs => rw [hM.eq_inner_smul S hu w, map_smul, a.fusion.tmul_smul, map_smul,
          hM.eq_inner_smul S hu (a.counit.toCLM _), ← hc]
        conv_lhs => rw [hM.eq_inner_smul S hu w]
        simp
        rfl
      show ⟪W i, a.fusion'.tmul η' x⟫_ℂ = ⟪e i, Z (a.fusion'.tmul η' x)⟫_ℂ
      rw [hZ η' _ x hw, hM.inner_tmul a.fusion' hu, IsScalar.vector_apply]
      have hηc : ⟪η i, (η' : S.space →L[ℂ] Y.space) u⟫_ℂ = c := by
        rw [ContinuousLinearMap.adjoint_inner_left, hr]
        exact ContinuousLinearMap.adjoint_inner_left a.counit.toCLM _ _
      simp [hu, hηc]
    have h' := congrArg (fun f : _ →L[ℂ] ℂ => f (a.unit.toCLM v)) h
    simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply] at h'
    refine h'.trans ?_
    rw [show Z (a.unit.toCLM v) = e i from (hZs v).trans (hξ i), inner_self_eq_norm_sq_to_K, he.1 i]
    simp
  set b := ∑ i, a.fusion.tmul (ξ i) (η i) with hb
  have hsum : ∀ {G : Type u} [NormedAddCommGroup G] [InnerProductSpace ℂ G] (w : Fin n → G),
      (∀ i j, ⟪w i, w j⟫_ℂ = if i = j then ⟪η i, η j⟫_ℂ else 0) →
      ⟪∑ i, w i, ∑ i, w i⟫_ℂ = ∑ i, ⟪η i, η i⟫_ℂ := fun w hw => by
    rw [sum_inner]
    simp [inner_sum, hw]
  have hbb : ⟪b, b⟫_ℂ = ∑ i, ⟪η i, η i⟫_ℂ := hsum _ fun i j => by
    rw [hN.inner_tmul a.fusion hv, hξ, hξ, orthonormal_iff_ite.1 he]
    split <;> simp
  have hWW : ⟪∑ i, W i, ∑ i, W i⟫_ℂ = ∑ i, ⟪η i, η i⟫_ℂ := hsum _ fun i j => by
    rw [hM.inner_tmul a.fusion' hu, IsScalar.vector_apply, IsScalar.vector_apply,
      orthonormal_iff_ite.1 he]
    split <;> simp [hu]
  have hrb : ⟪r, b⟫_ℂ = ⟪b, b⟫_ℂ := by
    rw [hbb, hb, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (ContinuousLinearMap.adjoint_inner_left (a.fusion.creation (ξ i)) (η i) r).symm
  have hble : ‖b‖ ≤ ‖r‖ := by
    have h1 : ‖b‖ * ‖b‖ ≤ ‖r‖ * ‖b‖ := by
      have h2 := congrArg Complex.re hrb
      rw [show (⟪b, b⟫_ℂ).re = ‖b‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) b] at h2
      nlinarith [re_inner_le_norm (𝕜 := ℂ) r b, show RCLike.re ⟪r, b⟫_ℂ = (⟪r, b⟫_ℂ).re from rfl]
    rcases (norm_nonneg b).eq_or_lt with h | h
    · rw [← h]
      exact norm_nonneg r
    · exact le_of_mul_le_mul_right h1 h
  have hWb : ‖∑ i, W i‖ = ‖b‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) b, hWW, hbb]
  calc (n : ℝ) = RCLike.re ⟪∑ i, W i, a.unit.toCLM v⟫_ℂ := by simp [hW]
    _ ≤ ‖∑ i, W i‖ * ‖a.unit.toCLM v‖ := re_inner_le_norm _ _
    _ ≤ ‖r‖ * ‖a.unit.toCLM v‖ := by
      rw [hWb]
      exact mul_le_mul_of_nonneg_right hble (norm_nonneg _)

/-- Over scalars a dualizable bimodule is finite-dimensional. -/
theorem finiteDimensional_of_isDualizable [Nontrivial H] [Nontrivial K] (hM : IsScalar M)
    (hN : IsScalar N) {X : Bimodule M N} (h : IsDualizable X) : FiniteDimensional ℂ X.space := by
  obtain ⟨Y, S, T, ⟨a⟩⟩ := h
  obtain ⟨u, hu⟩ := IsScalar.exists_norm_eq_one S
  obtain ⟨v, hv⟩ := IsScalar.exists_norm_eq_one T
  by_contra hX
  obtain ⟨n, hn⟩ := exists_nat_gt (‖ContinuousLinearMap.adjoint a.counit.toCLM u‖ *
    ‖a.unit.toCLM v‖)
  let b := Module.Basis.ofVectorSpace ℂ X.space
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℂ X.space) :=
    not_finite_iff_infinite.1 fun _ => hX (Module.Finite.of_basis b)
  have hli : LinearIndependent ℂ fun i : Fin n => b (Infinite.natEmbedding _ i) :=
    b.linearIndependent.comp _ ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  exact absurd (natCast_le_norm_mul_norm hM hN a hu hv
    (InnerProductSpace.gramSchmidtNormed_orthonormal hli)) (not_le.2 hn)

/-- An adjoint of a zero bimodule is zero. -/
theorem eq_zero_of_adjunction {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N M} (a : Adjunction S T X Y) [Subsingleton X.space]
    (η : S.boundedVectors Y) (v : S.space) : (η : S.space →L[ℂ] Y.space) v = 0 := by
  obtain ⟨Z, hZ, hZs⟩ := a.triangle' η
  have h0 : ∀ t : a.fusion.toBimodule.space, t = 0 := fun t => by
    have h : ContinuousLinearMap.id ℂ a.fusion.toBimodule.space = 0 :=
      a.fusion.ext_tmul fun ξ y => by
        show a.fusion.tmul ξ y = 0
        have hξ : ξ = 0 := Subtype.ext (ContinuousLinearMap.ext fun w => Subsingleton.elim _ _)
        have h := a.fusion.add_tmul 0 0 y
        rw [add_zero, left_eq_add] at h
        rw [hξ, h]
    exact congrArg (fun f : a.fusion.toBimodule.space →L[ℂ] a.fusion.toBimodule.space => f t) h
  rw [← hZs v, h0 ((Hom.adjoint a.counit).toCLM v), map_zero]

section Euclidean

open ScalarBimodule

variable (n : ℕ)

/-- `ℂⁿ` is adjoint to itself over the scalars, by the sum of `eⱼ ⊗ eⱼ`. -/
theorem exists_adjunction_euclidean :
    Nonempty (Adjunction standard standard (ofSpace (EuclideanSpace ℂ (Fin n)))
      (ofSpace (EuclideanSpace ℂ (Fin n)))) := by
  set X := ofSpace (EuclideanSpace ℂ (Fin n))
  obtain ⟨F⟩ := standard.nonempty_relativeTensorProduct X X
  let e : Fin n → X.space := fun j => EuclideanSpace.single j (1 : ℂ)
  let o : standard.space := (1 : ℂ)
  have h1 : ‖o‖ = 1 := norm_one (α := ℂ)
  let E : Fin n → standard.boundedVectors X := fun j => isScalar.vector standard X o (e j)
  have hE : ∀ j, (E j : standard.space →L[ℂ] X.space) o = e j := fun j => by
    simp [E, h1]
  let R := ∑ j, F.tmul (E j) (e j)
  have hC : ∀ j η (x : X.space), ContinuousLinearMap.adjoint (F.creation (E j)) (F.tmul η x) =
      ⟪e j, (η : standard.space →L[ℂ] X.space) o⟫_ℂ • x := fun j η x => by
    refine ext_inner_left ℂ fun z => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
    show ⟪F.tmul (E j) z, F.tmul η x⟫_ℂ = _
    rw [isScalar.inner_tmul F h1, hE]
  have hR : ∀ η (x : X.space), ⟪R, F.tmul η x⟫_ℂ =
      ∑ j, ⟪e j, (η : standard.space →L[ℂ] X.space) o⟫_ℂ * ⟪e j, x⟫_ℂ := fun η x => by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [isScalar.inner_tmul F h1, hE]
  obtain ⟨r, hr⟩ := exists_hom_eq isScalar isScalar (X := F.toBimodule) (Y := standard.toBimodule)
    (innerSL ℂ R)
  obtain ⟨s, hs⟩ := exists_hom_eq isScalar isScalar (X := standard.toBimodule) (Y := F.toBimodule)
    (ContinuousLinearMap.toSpanSingleton ℂ R)
  have htri : ∀ (r : F.toBimodule ⟶ standard.toBimodule) (s : standard.toBimodule ⟶ F.toBimodule),
      (∀ t, r.toCLM t = ⟪R, t⟫_ℂ) → (∀ c : ℂ, s.toCLM c = c • R) → IsTriangle F F r s := by
    intro r s hr hs ξ
    refine ⟨∑ j, ⟪e j, (ξ : standard.space →L[ℂ] X.space) o⟫_ℂ •
      ContinuousLinearMap.adjoint (F.creation (E j)), fun η m x hm => ?_, fun c => ?_⟩
    · have h : (m : ℂ →L[ℂ] ℂ) 1 =
          ⟪R, F.tmul ξ ((η : standard.space →L[ℂ] X.space) o)⟫_ℂ := by
        rw [← hr, ← hm o]
        show _ = act ℂ m (1 : ℂ)
        simp [act]
      have hm' : X.left m x = (m : ℂ →L[ℂ] ℂ) 1 • x := rfl
      rw [hm', h, hR, Finset.sum_smul]
      simp [hC, smul_smul]
    · have hsum : ∀ j, ContinuousLinearMap.adjoint (F.creation (E j)) R = e j := fun j => by
        simp only [R, map_sum, hC, hE]
        simp only [e]
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
          ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr' (EuclideanSpace.single j 1))
        rw [EuclideanSpace.basisFun_apply]
        congr 1
        erw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
        by_cases hjk : j = k
        · subst hjk
          rfl
        · simp [hjk, Ne.symm hjk]
      have hξ : ∑ j, ⟪e j, (ξ : standard.space →L[ℂ] X.space) o⟫_ℂ • e j =
          (ξ : standard.space →L[ℂ] X.space) o := by
        refine Eq.trans ?_ ((EuclideanSpace.basisFun (Fin n) ℂ).sum_repr'
          ((ξ : standard.space →L[ℂ] X.space) o))
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [EuclideanSpace.basisFun_apply]
        rfl
      have hc : (ξ : standard.space →L[ℂ] X.space) c =
          (show ℂ from c) • (ξ : standard.space →L[ℂ] X.space) o := by
        conv_lhs => rw [show c = (show ℂ from c) • o from (mul_one (show ℂ from c)).symm]
        exact map_smul _ _ _
      rw [show s.toCLM c = (show ℂ from c) • R from hs _, map_smul, hc]
      simp [hsum, hξ]
  refine ⟨.ofTriangle F F s r (htri r s (fun t => by rw [hr]; rfl) (fun c => by rw [hs]; rfl))
    (htri _ _ (fun t => ?_) (fun c => ?_))⟩
  · show ContinuousLinearMap.adjoint s.toCLM t = ⟪R, t⟫_ℂ
    rw [hs]
    refine ext_inner_left ℂ fun z => (ContinuousLinearMap.adjoint_inner_right _ _ _).trans ?_
    show ⟪(show ℂ from z) • R, t⟫_ℂ = ⟪(show ℂ from z), ⟪R, t⟫_ℂ⟫_ℂ
    rw [inner_smul_left, RCLike.inner_apply']
  · show ContinuousLinearMap.adjoint r.toCLM c = c • R
    rw [hr]
    refine ext_inner_left ℂ fun z => (ContinuousLinearMap.adjoint_inner_right _ _ _).trans ?_
    show ⟪⟪R, z⟫_ℂ, c⟫_ℂ = ⟪z, c • R⟫_ℂ
    rw [inner_smul_right, RCLike.inner_apply', inner_conj_symm, mul_comm]

/-- `ℂⁿ` is dualizable over the scalars. -/
theorem isDualizable_euclidean : IsDualizable (ofSpace (EuclideanSpace ℂ (Fin n))) :=
  ⟨_, _, _, exists_adjunction_euclidean n⟩

/-- The zero space is not adjoint to a line. -/
theorem isEmpty_adjunction_zero_left :
    IsEmpty (Adjunction standard standard (ofSpace (EuclideanSpace ℂ (Fin 0)))
      (ofSpace (EuclideanSpace ℂ (Fin 1)))) := ⟨fun a => by
  have : Subsingleton (ofSpace (EuclideanSpace ℂ (Fin 0))).space :=
    inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))
  have h := eq_zero_of_adjunction a
    (isScalar.vector standard _ (1 : ℂ) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ))) (1 : ℂ)
  have h2 : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) = 0 := h
  simp at h2⟩

/-- A line is not adjoint to the zero space. -/
theorem isEmpty_adjunction_zero_right :
    IsEmpty (Adjunction standard standard (ofSpace (EuclideanSpace ℂ (Fin 1)))
      (ofSpace (EuclideanSpace ℂ (Fin 0)))) := ⟨fun a => by
  obtain ⟨Z, hZ, hZs⟩ := a.triangle
    (isScalar.vector standard _ (1 : ℂ) (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)))
  have hid : ContinuousLinearMap.id ℂ a.fusion'.toBimodule.space = 0 :=
    a.fusion'.ext_tmul fun η x => by
      have : Subsingleton (ofSpace (EuclideanSpace ℂ (Fin 0))).space :=
        inferInstanceAs (Subsingleton (EuclideanSpace ℂ (Fin 0)))
      have hη : η = 0 := Subtype.ext (ContinuousLinearMap.ext fun w => Subsingleton.elim _ _)
      have h := a.fusion'.add_tmul 0 0 x
      rw [add_zero, left_eq_add] at h
      show a.fusion'.tmul η x = 0
      rw [hη, h]
  have h0 : a.unit.toCLM (1 : ℂ) = 0 :=
    congrArg (fun f : a.fusion'.toBimodule.space →L[ℂ] a.fusion'.toBimodule.space =>
      f (a.unit.toCLM (1 : ℂ))) hid
  have h := (hZs (1 : ℂ)).symm.trans (congrArg Z h0)
  have h2 : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • EuclideanSpace.single (0 : Fin 1) (1 : ℂ) = 0 :=
    h.trans (map_zero Z)
  simp at h2⟩

/-- On the identity of the scalars the unit determines the counit. -/
theorem counit_unique_standard (a : Adjunction standard standard standard.toBimodule
    standard.toBimodule) (r : a.fusion.toBimodule ⟶ standard.toBimodule)
    (h : IsLeftZigzag (X := standard.toBimodule) (Y := standard.toBimodule) a.fusion a.fusion' r
      a.unit) : r = a.counit :=
  counit_unique a r h

/-- The sequence space `ℓ²` is not dualizable over the scalars. -/
theorem not_isDualizable_l2 : ¬ IsDualizable (ofSpace (lp (fun _ : ℕ => ℂ) 2)) := fun h => by
  have : FiniteDimensional ℂ (lp (fun _ : ℕ => ℂ) 2) :=
    finiteDimensional_of_isDualizable isScalar isScalar h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
    (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2)).orthonormal.linearIndependent

end Euclidean

end VonNeumannAlgebra.Bimodule.AdjunctionTests

end
