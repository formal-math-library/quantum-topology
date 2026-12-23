import Canon.Lemmas.TensorCat.CoendAntipodeUnique
import Canon.Lemmas.TensorCat.VecG.CoendAntipodeMatrix
import Canon.Lemmas.TensorCat.VecG.GaussIntegrals
import Canon.Lemmas.TensorCat.VecG.CoendHopfQuotient

/-!
# Tests for the antipode of the coend

* Link: the axiom holds for the morphism that the tangle of the source defines, and for no other: in
  `C` itself (`isCoendAntipode_iff_tangle`, `existsUnique_isCoendAntipode`) and for a Hopf algebra
  over a functor (`isCoendAntipode_iff_isDualCoendAntipode`, `antipode_unique`).
* Example: for graded vector spaces of a finite abelian group, as for those of `ℤ/3`, the unit is
  `e_1` and the antipode is `e_g ↦ e_{g⁻¹}` (`isCoendAntipode_cyclicThree`); it is an involution
  (`antipode_comp_self`).
* Link: for the Hopf algebra structure of `TensorCat.IsCoendHopfAlgebra` on the group algebra
  the unit and the antipode are these (`isCoendAntipode_hopfObj`).
* Non-example: the identity of the coend of `ℤ/3` (`not_isCoendAntipode_id`).
-/

namespace TensorCat

namespace CoendAntipodeSanity

open CategoryTheory MonoidalCategory VecG groupCohomology
open scoped MonObj ComonObj HopfObj

section Tangle

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} [HopfObj F] {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}
  {hF : IsDualCoend ι F i} (hm : IsDualCoendMul ι hF μ[F]) (h : IsCoendHopfAlgebra ι F i)

include h

/-- Choice. The Hopf algebra of a coend has one antipode only. -/
theorem antipode_unique {a a' : F ⟶ F} (ha : IsCoendAntipode ι hm a)
    (ha' : IsCoendAntipode ι hm a') : a = a' := by
  have hb (b : F ⟶ F) (hb : IsCoendAntipode ι hm b) :
      Δ[F] ≫ b ▷ F ≫ F ◁ 𝟙 F ≫ μ[F] = ε[F] ≫ coendUnit ι i := by
    refine hF.hom_ext fun X => ?_
    rw [reassoc_of% h.2.2 X, reassoc_of% h.2.1 X, ← (hb X).1, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  let x : Conv F F := a
  let x' : Conv F F := a'
  let e : Conv F F := 𝟙 F
  let s : Conv F F := 𝒮[F]
  have hs : e * s = 1 := by
    change Δ[F] ≫ 𝟙 F ▷ F ≫ F ◁ 𝒮[F] ≫ μ[F] = ε[F] ≫ η[F]
    rw [id_whiskerRight, Category.id_comp, HopfObj.antipode_right]
  have hx : x * e = x' * e := (hb a ha).trans (hb a' ha').symm
  calc x = x * e * s := by rw [mul_assoc, hs, mul_one]
    _ = x' := by rw [hx, mul_assoc, hs, mul_one]

/-- Link. The antipode given by the axiom is the one given by the tangle of the source. -/
theorem isCoendAntipode_iff_isDualCoendAntipode {a : F ⟶ F} :
    IsCoendAntipode ι hm a ↔ IsDualCoendAntipode ι F i a := by
  refine ⟨fun ha => ?_, fun ha => ha.isCoendAntipode hm⟩
  obtain ⟨a', ha', -⟩ := hF.2 _ hF.1.dualCoendAntipodeTangle
  have ha' : IsDualCoendAntipode ι F i a' := ⟨hF, ha'⟩
  exact antipode_unique hm h ha (ha'.isCoendAntipode hm) ▸ ha'

end Tangle

section Identity

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i} {m : F ⊗ F ⟶ F}

/-- Choice. A coend in `C` itself has exactly one antipode: its multiplication is associative, with
the unit `i_𝟙`. -/
theorem existsUnique_isCoendAntipode (hm : IsDualCoendMul (𝟭 C) hF m) :
    ∃! a, IsCoendAntipode (𝟭 C) hm a := by
  obtain ⟨a, ha⟩ := hF.exists_isDualCoendAntipode
  exact ⟨a, ha.isCoendAntipode hm, fun b hb => hb.unique (ha.isCoendAntipode hm)⟩

/-- Link. That antipode is the tangle of the source. -/
theorem isCoendAntipode_iff_tangle (hm : IsDualCoendMul (𝟭 C) hF m) {a : F ⟶ F} :
    IsCoendAntipode (𝟭 C) hm a ↔ IsDualCoendAntipode (𝟭 C) F i a := by
  refine ⟨fun h => ?_, fun h => h.isCoendAntipode hm⟩
  obtain ⟨b, hb⟩ := hF.exists_isDualCoendAntipode
  exact h.unique (hb.isCoendAntipode hm) ▸ hb

end Identity

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ) (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1 in
/-- Property. The antipode is an involution. -/
theorem antipode_comp_self {a : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶
      coendObj k (mulAbelianCocycles₃.toCocycle ζ)}
    (h : IsCoendAntipode (𝟭 _) (isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj) a) :
    a ≫ a = 𝟙 _ := by
  rw [(isCoendAntipode_iff ζ h1 _ a).1 h]
  apply hom_ext
  intro (g : G) (x : G)
  rw [mat_comp_apply, mat_id_apply]
  change ∑ j : G, _ = _
  simp only [mat_coendAntipode, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, inv_inv]

include h1 in
/-- Link. The unit and the antipode of the Hopf algebra of the coend are these. -/
theorem isCoendAntipode_hopfObj :
    letI := coendHopfObj ζ h1 1
    IsCoendAntipode (𝟭 _) (isDualCoendMul_coendMul ζ h1 isDualCoend_coendObj)
        (𝒮[coendObj k (mulAbelianCocycles₃.toCocycle ζ)]) ∧
      coendUnit (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) coendι =
        η[coendObj k (mulAbelianCocycles₃.toCocycle ζ)] := by
  refine ⟨(isCoendAntipode_iff ζ h1 _ _).2 ?_, ?_⟩
  · change shiftInv ζ 1 = _
    apply hom_ext
    intro (g : G) (h : G)
    rw [shiftInv, mat_smap, mat_coendAntipode]
    change (if g⁻¹ * 1 * 1 = h then (1 : k) else 0) = _
    rw [mul_one, mul_one]
  · rw [coendUnit_eq ζ h1]
    change _ = shiftOne ζ 1
    apply hom_ext
    intro u (g : G)
    rw [shiftOne, mat_smap, mat_coendBasis]
    exact if_congr eq_comm rfl rfl

/-- Example. The antipode of the coend of `ℤ/3` sends `e_g` to `e_{-g}`. -/
theorem isCoendAntipode_cyclicThree :
    IsCoendAntipode (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
      (isDualCoendMul_coendMul cyclicThreeComplex cyclicThreeComplex_assoc isDualCoend_coendObj)
      (coendAntipode cyclicThreeComplex).hom :=
  (isCoendAntipode_iff _ cyclicThreeComplex_assoc _ _).2 rfl

/-- Non-example. The identity is no antipode of the coend of `ℤ/3`. -/
theorem not_isCoendAntipode_id :
    ¬ IsCoendAntipode (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
      (isDualCoendMul_coendMul cyclicThreeComplex cyclicThreeComplex_assoc isDualCoend_coendObj)
      (𝟙 _) := by
  intro h
  let g : (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)).ι :=
    (Multiplicative.ofAdd (1 : ZMod 3) : Multiplicative (ZMod 3))
  have h' := congrArg (fun T => mat T g g)
    ((isCoendAntipode_iff _ cyclicThreeComplex_assoc _ _).1 h)
  rw [mat_id_apply_self] at h'
  change (1 : ℂ) =
    if (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd 1 then 1 else 0 at h'
  rw [if_neg (by decide)] at h'
  exact one_ne_zero h'

end CoendAntipodeSanity

end TensorCat
