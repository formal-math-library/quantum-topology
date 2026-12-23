import Canon.TensorCat.PreMetricGroupOf
import Canon.TensorCat.PreMetricGroupCategory
import Canon.Lemmas.MetricGroup.Examples
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.SimpleFamily
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests for the pre-metric group of a pointed braided category

* A category `C(G, q)` with twist has the pre-metric group `(G, q)`.
* The value of the form is the scalar of the braiding of each simple object with itself, and two
  pre-metric groups of one category are isometric.
* The graded vector spaces of an abelian 3-cocycle `(ω, c)` have the group itself with
  `q g = c g g`; the semion has `ℤ/2` with `q 1 = i`, neither the trivial nor the sign form,
  and the category of the trivial group has not a group with two elements.
-/

namespace TensorCat

namespace PreMetricGroupOfSanity

universe w v u x x'

open CategoryTheory MonoidalCategory groupCohomology

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A category `C(G, q)` with its twist has the pre-metric group `(G, q)`. -/
theorem of_isPreMetricGroupCategory [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {G : Type x}
    [CommGroup G] [Finite G] {q : G → kˣ} (h : IsPreMetricGroupCategory k θ q)
    (Q : QuadraticMap ℤ (Additive G) (Additive kˣ))
    (hQ : ∀ g, Q (Additive.ofMul g) = Additive.ofMul (q g)) :
    IsPreMetricGroupOf k C { carrier := Additive G, form := Q } := by
  obtain ⟨-, hp, X, hs, hu, hm, hb, -⟩ := h
  refine ⟨fun a => X (Additive.toMul a.toAdd), ⟨fun a => hs _, fun S hS => ?_, fun a b => hm _ _,
    hp, ?_⟩, fun a S ⟨e⟩ => ?_⟩
  · obtain ⟨g, hg, huniq⟩ := hu S hS
    exact ⟨Multiplicative.ofAdd (Additive.ofMul g), hg, fun b hb' =>
      congrArg (fun g => Multiplicative.ofAdd (Additive.ofMul g)) (huniq _ hb')⟩
  · exact inferInstanceAs (Finite (Multiplicative (Additive G)))
  · refine braiding_self_eq_smul_of_iso e.symm ?_
    change _ = ((Additive.toMul (Q (Additive.ofMul (Additive.toMul a.toAdd))) : kˣ) : k) • _
    rw [hQ]
    exact hb _

/-- The value of the form is the scalar of the braiding of every simple object of that class
with itself; in particular that scalar is the same throughout the class. -/
theorem exists_class_scalar {P : PreMetricGroup.{x} kˣ} (h : IsPreMetricGroupOf k C P) (X : C)
    (hX : Simple X) : ∃ a : P.carrier, ∀ Y : C, Nonempty (Y ≅ X) →
      (β_ Y Y).hom = ((Additive.toMul (P.form a) : kˣ) : k) • 𝟙 (Y ⊗ Y) := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨a, ⟨e⟩⟩ := hf.exists_iso X hX
  exact ⟨a.toAdd, fun Y ⟨i⟩ => hb a Y ⟨i ≪≫ e⟩⟩

/-- Two pre-metric groups of one category are isometric. -/
theorem nonempty_isometryEquiv {P : PreMetricGroup.{x} kˣ} {P' : PreMetricGroup.{x'} kˣ}
    (h : IsPreMetricGroupOf k C P) (h' : IsPreMetricGroupOf k C P') :
    Nonempty (P.form.IsometryEquiv P'.form) := by
  obtain ⟨f, hf, hb⟩ := h
  obtain ⟨f', hf', hb'⟩ := h'
  obtain ⟨e, he⟩ := hf.exists_mulEquiv hf'
  refine ⟨{ toLinearEquiv := (AddEquiv.toMultiplicative.symm e).toIntLinearEquiv,
            map_app' := fun a => ?_ }⟩
  have hs : Simple (f (Multiplicative.ofAdd a) ⊗ f (Multiplicative.ofAdd a)) :=
    hf.simple_tensor (hf.simple _) (hf.simple _)
  have h1 := hb (Multiplicative.ofAdd a) _ ⟨Iso.refl _⟩
  have h2 := hb' (e (Multiplicative.ofAdd a)) _ (he (Multiplicative.ofAdd a))
  have h3 := smul_id_injective_of_simple _ (h2.symm.trans h1)
  exact congrArg Additive.ofMul (Units.ext h3)

end General

/-- The graded vector spaces of an abelian 3-cocycle `(ω, c)` have the pre-metric group of the
group itself, with `q g = c g g`. -/
theorem vecG {k : Type w} [Field k] {G : Type x} [CommGroup G] [Finite G]
    (ζ : mulAbelianCocycles₃ G kˣ) (Q : QuadraticMap ℤ (Additive G) (Additive kˣ))
    (hQ : ∀ g, Q (Additive.ofMul g) = Additive.ofMul (ζ.1.2 g g)) :
    IsPreMetricGroupOf k (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      { carrier := Additive G, form := Q } := by
  refine ⟨fun a => VecG.single k _ (Additive.toMul a.toAdd),
    (VecG.isGroupOfSimples_single k _).comp_mulEquiv
      (MulEquiv.multiplicativeAdditive G), fun a S ⟨e⟩ => ?_⟩
  refine (VecG.braiding_self_of_iso_single ζ e).trans ?_
  change _ = ((Additive.toMul (Q (Additive.ofMul (Additive.toMul a.toAdd))) : kˣ) : k) • _
  rw [hQ]
  rfl

section Semion

open MetricGroupExamples

/-- The pre-metric group `ℤ/2` with `q 1 = i`. -/
noncomputable def semP : PreMetricGroup.{0} ℂˣ where
  carrier := ZMod 2
  form := QuadraticMap.ofMul semFun semFun_neg semFun_bimul

/-- The pre-metric group `ℤ/2` with the trivial form. -/
def oneP : PreMetricGroup.{0} ℂˣ where
  carrier := ZMod 2
  form := 0

/-- The pre-metric group `ℤ/2` with `q 1 = -1`. -/
noncomputable def sgnP : PreMetricGroup.{0} ℂˣ where
  carrier := ZMod 2
  form := QuadraticMap.ofMul sgnFun sgnFun_neg sgnFun_bimul

/-- The semion category has the pre-metric group `ℤ/2` with `q 1 = i`. -/
theorem semion_semP :
    IsPreMetricGroupOf ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) semP := by
  refine ⟨fun a => VecG.single ℂ _ a, VecG.isGroupOfSimples_single ℂ _, fun a S ⟨e⟩ => ?_⟩
  refine (VecG.braiding_self_of_iso_single _ e).trans ?_
  have key : ∀ b : Multiplicative (ZMod 2), VecG.semion.1.2 b b = semFun b.toAdd := fun b => by
    rw [VecG.semion_braid]
    rcases VecG.eq_one_or_eq_genTwo b with rfl | rfl
    · rw [if_neg fun h => VecG.one_ne_genTwo h.1]
      exact ((congrArg gaussUnit (show semG 0 = 1 by decide)).trans gaussUnit.map_one).symm
    · rw [if_pos ⟨rfl, rfl⟩]
      exact Units.ext gaussUnit_iG.symm
  exact congrArg (fun u : ℂˣ => (u : ℂ) • 𝟙 (S ⊗ S)) (key a)

/-- The semion category does not have the group `ℤ/2` with the trivial form, nor with the sign
form. -/
theorem semion_not_oneP_sgnP :
    ¬ IsPreMetricGroupOf ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) oneP ∧
      ¬ IsPreMetricGroupOf ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) sgnP := by
  have key (P : PreMetricGroup.{0} ℂˣ)
      (h : IsPreMetricGroupOf ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) P) :
      ∃ x : P.carrier, ((Additive.toMul (P.form x) : ℂˣ) : ℂ) = Complex.I := by
    obtain ⟨e⟩ := nonempty_isometryEquiv semion_semP h
    let one' : semP.carrier := (1 : ZMod 2)
    refine ⟨e one', ?_⟩
    rw [e.map_app one']
    exact gaussUnit_iG
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := key _ h
    have : (1 : ℂ) = Complex.I := hx
    simpa using congrArg Complex.re this
  · obtain ⟨x, hx⟩ := key _ h
    have h4 : ((sgnFun x : ℂˣ) : ℂ) = Complex.I := hx
    have h2 : sgnFun x * sgnFun x = 1 := by
      change gaussUnit (sgnG x) * gaussUnit (sgnG x) = 1
      rw [← map_mul, gaussUnit_eq_one_iff]
      exact (by decide : ∀ y : ZMod 2, sgnG y * sgnG y = 1) x
    have h5 := congrArg Units.val h2
    rw [Units.val_mul, h4, Complex.I_mul_I, Units.val_one] at h5
    norm_num at h5

/-- The vector spaces graded by the trivial group do not have a group with two elements. -/
theorem not_oneP_trivial_group :
    ¬ IsPreMetricGroupOf ℂ
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit ℂˣ))) oneP := by
  rintro ⟨f, hf, -⟩
  obtain ⟨e, -⟩ := hf.exists_mulEquiv
    (VecG.isGroupOfSimples_single ℂ
      (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ PUnit ℂˣ)))
  have h : Multiplicative.ofAdd (1 : ZMod 2) = 1 := e.injective (Subsingleton.elim _ _)
  revert h
  decide

end Semion

end PreMetricGroupOfSanity

end TensorCat
