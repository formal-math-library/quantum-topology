import Canon.DouglasReutter.PentagonComposition.Sanity
import Canon.Lemmas.Links2.DouglasReutter.LineLabel
import Canon.Lemmas.Links2.DouglasReutter.TenJ
import Canon.Published2.DouglasReutter.SummedTenJ

/-!
# Tests for the summed normalized 10j symbols

* Between two labels the positive map is `Z+` times the dimension of `[024]`, the negative map `Z-`
  times the dimensions of `[013]`, `[123]`, `[134]` over that of `[13]`.
* The coefficients of the negative map followed by the positive one are the weighted contractions
  of two 10j symbols along the long side that occur in the proof of the Pachner moves.
* The negative map is a section of the positive one: it is injective, and the positive one is
  surjective.
* In the 2-category of words graded by `ℤ/4`, where the lines of degree `1` have dimension `-1` and
  the object has the dimension `4`, the maps have the coefficients `i` and `-i / 4`.
-/

namespace Published2.DouglasReutter.SummedTenJSanity

open CategoryTheory Bicategory SemistrictMonoidal
open _root_.DouglasReutter _root_.DouglasReutter.SimplexLabel
open scoped DirectSum TensorProduct

universe w' w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) {ω : Skeleton M}
  {σ : SimplexLabel M 4} (hσ : σ.IsIn ω)

open scoped Classical in
/-- The component of the positive map between two labels is `Z+`, with the dimension of the label
`[024]`. -/
theorem component_summedPos (l : σ.LongLabel ω) (g : σ.ShortLabel ω)
    (x : σ.LongSpace ω k true l) :
    DirectSum.component k _ _ g (summedPos h S hσ (DirectSum.lof k _ (σ.LongSpace ω k true) l x)) =
      h.dim S g.1 • σ.zPos ω h S hσ l g x :=
  have : Finite (σ.ShortLabel ω) := (ω.finite_hom h _ _ _).to_subtype
  TenJ.component_toModule_lof (A := σ.LongSpace ω k true) (C := σ.ShortSpace ω k true)
    (fun _ g => h.dim S g.1) (σ.zPos ω h S hσ) l g x

open scoped Classical in
/-- The component of the negative map between two labels is `Z-`, with the dimensions of the labels
inside the long side. -/
theorem component_summedNeg (g : σ.ShortLabel ω) (l : σ.LongLabel ω)
    (x : σ.ShortSpace ω k true g) :
    DirectSum.component k _ _ l (summedNeg h S hσ (DirectSum.lof k _ (σ.ShortSpace ω k true) g x)) =
      (h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
        h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩) • σ.zNeg ω h S hσ g l x :=
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  TenJ.component_toModule_lof (A := σ.ShortSpace ω k true) (C := σ.LongSpace ω k true)
    (fun _ l => h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
      h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩) (σ.zNeg ω h S hσ) g l x

open scoped Classical in
/-- The components of the negative map followed by the positive one: the sum over all labels inside
the long side. -/
theorem component_summedPos_summedNeg (g g' : σ.ShortLabel ω) (x : σ.ShortSpace ω k true g) :
    DirectSum.component k _ _ g' (summedPos h S hσ (summedNeg h S hσ
      (DirectSum.lof k _ (σ.ShortSpace ω k true) g x))) =
      ∑ᶠ l : σ.LongLabel ω, (h.dim S g'.1 *
        (h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
          h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩)) •
        σ.zPos ω h S hσ l g' (σ.zNeg ω h S hσ g l x) :=
  have : Finite ω.obj := (ω.finite_obj h).to_subtype
  have := fun A X Y => (ω.finite_hom h A X Y).to_subtype
  TenJ.component_toModule_comp (A := σ.LongSpace ω k true) (C := σ.ShortSpace ω k true)
    (fun _ g => h.dim S g.1) (σ.zPos ω h S hσ)
    (fun _ l => h.dim S l.2.1.1 * h.dim S l.2.2.1.1 * h.dim S l.2.2.2.1 /
      h.simpleDim S ⟨l.1.1, ω.isSimple_of_mem l.1.2⟩) (σ.zNeg ω h S hσ) g g' x

set_option maxHeartbeats 800000 in
-- the unifier compares nested tensor spaces of the two factors
open scoped Classical in
/-- The coefficients of the negative map followed by the positive one are the weighted contractions
of the two 10j symbols along the long side. -/
theorem shortPairing_summedPos_summedNeg (g g' : σ.ShortLabel ω)
    (a₁ : SignHom true (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4)) (assocRight M (σ.tri 2 3 4) g.1))
    (a₃ : SignHom true (assocLeft M (σ.tri 0 1 2) g.1) (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4)))
    (b₁ : SignHom false (assocLeft M (σ.tri 0 2 3) (σ.tri 0 3 4))
      (assocRight M (σ.tri 2 3 4) g'.1))
    (b₃ : SignHom false (assocLeft M (σ.tri 0 1 2) g'.1)
      (assocRight M (σ.tri 1 2 4) (σ.tri 0 1 4))) :
    TenJ.shortPairing σ ω h S false g' (DirectSum.component k _ _ g' (summedPos h S hσ
      (summedNeg h S hσ (DirectSum.lof k _ (σ.ShortSpace ω k true) g (a₁ ⊗ₜ[k] a₃)))))
        (b₁ ⊗ₜ[k] b₃) =
      h.dim S g'.1 * Moves.longSum h S (σ.tri 0 1 2) (σ.tri 0 2 3) (σ.tri 0 3 4) (σ.tri 0 1 4)
        (σ.tri 1 2 4) (σ.tri 2 3 4) g'.1 g.1 (TenJ.objFamily ω h)
        (TenJ.family₀₁₃ h hσ) (TenJ.family₁₂₃ h hσ) (TenJ.family₁₃₄ h hσ) b₃ b₁ a₃ a₁ :=
  (congrArg (fun x => TenJ.shortPairing σ ω h S false g' x (b₁ ⊗ₜ[k] b₃))
    (component_summedPos_summedNeg h S hσ g g' (a₁ ⊗ₜ[k] a₃))).trans
      (TenJ.shortPairing_finsum_zPos_zNeg h S hσ g g' a₁ a₃ b₁ b₃)

open scoped Classical in
/-- **The negative map is a section of the positive one** (Corollary 4.3.10 of the source). -/
theorem summedPos_comp_summedNeg [CharZero k] :
    summedPos h S hσ ∘ₗ summedNeg h S hσ = LinearMap.id :=
  DirectSum.linearMap_ext _ fun g => LinearMap.ext fun x => DirectSum.ext_component k fun g' =>
    (component_summedPos_summedNeg h S hσ g g' x).trans (TenJ.finsum_zPos_zNeg h S hσ g g' x)

open scoped Classical in
/-- The negative map is injective and the positive one surjective. -/
theorem injective_summedNeg_and_surjective_summedPos [CharZero k] :
    Function.Injective (summedNeg h S hσ) ∧ Function.Surjective (summedPos h S hσ) :=
  have hc : summedPos h S hσ ∘ₗ summedNeg h S hσ = LinearMap.id := summedPos_comp_summedNeg h S hσ
  ⟨LinearMap.injective_of_comp_eq_id (summedNeg h S hσ) (summedPos h S hσ) hc,
    LinearMap.surjective_of_comp_eq_id (summedNeg h S hσ) (summedPos h S hσ) hc⟩

end General

section Example

open GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

open scoped Classical in
/-- In the 2-category of words graded by `ℤ/4`, with the spherical structure for which the lines of
degree `1` have dimension `-1`, the negative map is a section of the positive one for every labelled
4-simplex. -/
theorem comp_zmod_four :
    let c := rootBichar 4 Complex.I Complex.I_pow_four
    let S := pivotalT c ZMod.stdAddChar stdAddChar_pow_four
    S.IsSpherical ∧ ∀ (σ : SimplexLabel (semistrict c) 4) (hσ : σ.IsIn (lineSkeleton c)),
      summedPos (isPrefusion c) S hσ ∘ₗ summedNeg (isPrefusion c) S hσ = LinearMap.id :=
  ⟨isSpherical_pivotalT _ _ _, fun _ hσ => summedPos_comp_summedNeg (isPrefusion _) _ hσ⟩

open PentagonCompositionSanity in
set_option maxHeartbeats 1600000 in
-- the unifier compares nested tensor spaces of the three factors
open scoped Classical in
/-- There the maps have the coefficients `i` and `-i / 4` for the lines of degree `1` and identity
matrices on the five tetrahedra. -/
theorem values_zmod_four :
    let c := rootBichar 4 Complex.I Complex.I_pow_four
    let S := pivotalT c ZMod.stdAddChar stdAddChar_pow_four
    let σ := constLabel c 1
    let ω := lineSkeleton c
    let h := isPrefusion c
    let hσ := constLabel_isIn c 1
    shortPairing σ ω h S false (constShort c 1)
        (DirectSum.component ℂ _ _ (constShort c 1) (summedPos h S hσ
          (DirectSum.lof ℂ _ (σ.LongSpace ω ℂ true) (constLong c 1)
            (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ]
              (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl))))))
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl)) =
          Complex.I ∧
      longPairing σ ω h S false (constLong c 1)
        (DirectSum.component ℂ _ _ (constLong c 1) (summedNeg h S hσ
          (DirectSum.lof ℂ _ (σ.ShortSpace ω ℂ true) (constShort c 1)
            (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl)))))
        (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ]
          (eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[ℂ] eqToHom (hom_eq_of_letters_eq rfl))) =
        -Complex.I / 4 := by
  intro c S σ ω h hσ
  have e : c 1 1 = Complex.I := rootBichar_one_one 4 Complex.I Complex.I_pow_four
  have hd : h.dim S (constShort c 1).1 = -1 :=
    (LineLabel.dim_short c h _ stdAddChar_pow_four 1).trans stdAddChar_one_sq
  have h1 : h.dim S (constLong c 1).2.1.1 = -1 := hd
  have h2 : h.dim S (constLong c 1).2.2.1.1 = -1 := hd
  have h3 : h.dim S (constLong c 1).2.2.2.1 = -1 := hd
  constructor
  · refine (congrArg (fun x => shortPairing σ ω h S false (constShort c 1) x _)
      (component_summedPos h S hσ (constLong c 1) (constShort c 1) _)).trans ?_
    rw [map_smul, LinearMap.smul_apply, zPos_const_twisted, hd, stdAddChar_one_sq, e, smul_eq_mul]
    ring
  · refine (congrArg (fun x => longPairing σ ω h S false (constLong c 1) x _)
      (component_summedNeg h S hσ (constShort c 1) (constLong c 1) _)).trans ?_
    rw [map_smul, LinearMap.smul_apply, zNeg_const_twisted, h1, h2, h3, simpleDimT_eq_card,
      stdAddChar_one_sq, e, Complex.inv_I, ZMod.card, smul_eq_mul]
    push_cast
    ring

end Example

end Published2.DouglasReutter.SummedTenJSanity
