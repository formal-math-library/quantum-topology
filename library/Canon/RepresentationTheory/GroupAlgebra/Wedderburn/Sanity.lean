import Canon.RepresentationTheory.GroupAlgebra.Wedderburn
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.SimpleRing.Basic

noncomputable section

open scoped MonoidAlgebra TensorProduct
open Module Complex

namespace Representation.WedderburnSanity

/-- The noncommutative division ring `ℍ[ℝ]` of real quaternions is a simple ring. -/
theorem isSimpleRing_quaternion : IsSimpleRing (Quaternion ℝ) := inferInstance

/-- A representation on the zero space is not absolutely indecomposable. -/
theorem not_isAbsolutelyIndecomposable_of_subsingleton {k G V : Type*} [Field k] [Monoid G]
    [AddCommGroup V] [Module k V] [Subsingleton V] (ρ : Representation k G V) :
    ¬ ρ.IsAbsolutelyIndecomposable := by
  intro h
  obtain ⟨⟨x, y, hxy⟩, -⟩ := h k
  have hz : ∀ t : k ⊗[k] V, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact hxy (by rw [hz x, hz y])

/-- Complementary subrepresentations are those with complementary underlying submodules. -/
lemma isCompl_of_toSubmodule {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V]
    [Module k V] {ρ : Representation k G V} {W₁ W₂ : Subrepresentation ρ}
    (h : IsCompl W₁.toSubmodule W₂.toSubmodule) : IsCompl W₁ W₂ := by
  constructor
  · rw [disjoint_iff]
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_inf]
    exact h.inf_eq_bot
  · rw [codisjoint_iff]
    apply Subrepresentation.toSubmodule_injective
    rw [Subrepresentation.toSubmodule_sup]
    exact h.sup_eq_top

section Transvection

variable (E : Type) [Field E]

/-- The nilpotent map `N(x₀, x₁) = (x₁, 0)` of `E²`. -/
def nilp : Module.End E (Fin 2 → E) where
  toFun x := ![x 1, 0]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

lemma nilp_mul_nilp : nilp E * nilp E = 0 :=
  LinearMap.ext fun x => funext fun i => by fin_cases i <;> simp [nilp]

lemma nilp_single_zero : nilp E (Pi.single 0 1) = 0 :=
  funext fun i => by fin_cases i <;> simp [nilp]

lemma nilp_single_one : nilp E (Pi.single 1 1) = Pi.single 0 1 :=
  funext fun i => by fin_cases i <;> simp [nilp]

/-- The representation `g ↦ 1 + c(g) N` of `Multiplicative A` on `E²`, for `c : A →+ E`. -/
def transvectionRep {A : Type} [AddCommGroup A] (c : A →+ E) :
    Representation E (Multiplicative A) (Fin 2 → E) where
  toFun g := 1 + c g.toAdd • nilp E
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul, map_add, add_smul, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, nilp_mul_nilp, smul_zero, add_zero]
    abel

lemma transvectionRep_ofAdd {A : Type} [AddCommGroup A] (c : A →+ E) (a : A) :
    transvectionRep E c (Multiplicative.ofAdd a) = 1 + c a • nilp E := rfl

/-- The transvection representation is absolutely indecomposable as soon as `c ≠ 0`: over every
extension `K`, each nonzero subrepresentation of `K ⊗ E²` contains `1 ⊗ e₀`. -/
theorem transvectionRep_isAbsolutelyIndecomposable {A : Type} [AddCommGroup A] (c : A →+ E)
    (a : A) (ha : c a ≠ 0) : (transvectionRep E c).IsAbsolutelyIndecomposable := by
  intro K _ _
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin 2) K (K ⊗[E] (Fin 2 → E)), ∀ i, b i = 1 ⊗ₜ Pi.single i 1 :=
    ⟨(Pi.basisFun E (Fin 2)).baseChange K, fun i => by simp⟩
  have hN0 : (nilp E).baseChange K (b 0) = 0 := by
    rw [hb, LinearMap.baseChange_tmul, nilp_single_zero, TensorProduct.tmul_zero]
  have hN1 : (nilp E).baseChange K (b 1) = b 0 := by
    rw [hb, hb, LinearMap.baseChange_tmul, nilp_single_one]
  have hN : ∀ x, (nilp E).baseChange K x = b.repr x 1 • b 0 := by
    intro x
    have hx := congrArg ((nilp E).baseChange K) (b.sum_repr x)
    rw [← hx, map_sum, Fin.sum_univ_two, map_smul, map_smul, hN0, hN1, smul_zero, zero_add]
  have hv : b 0 ≠ 0 := b.ne_zero 0
  have hρ : ∀ w, (transvectionRep E c).baseChange K (Multiplicative.ofAdd a) w - w =
      algebraMap E K (c a) • b.repr w 1 • b 0 := by
    intro w
    rw [Representation.baseChange_apply, transvectionRep_ofAdd, LinearMap.baseChange_add,
      LinearMap.baseChange_one, LinearMap.baseChange_smul, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.smul_apply, add_sub_cancel_left, hN, algebraMap_smul]
  have key : ∀ W : Subrepresentation ((transvectionRep E c).baseChange K), W ≠ ⊥ →
      b 0 ∈ W.toSubmodule := by
    intro W hW
    have hW' : W.toSubmodule ≠ ⊥ := fun h => hW (Subrepresentation.toSubmodule_injective h)
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'
    by_cases h1 : b.repr w 1 = 0
    · have hw : b.repr w 0 • b 0 = w := by
        have := b.sum_repr w
        rwa [Fin.sum_univ_two, h1, zero_smul, add_zero] at this
      have h0 : b.repr w 0 ≠ 0 := fun h => hw0 (by rw [← hw, h, zero_smul])
      rw [← hw] at hwW
      exact (W.toSubmodule.smul_mem_iff h0).mp hwW
    · have hmem := W.toSubmodule.sub_mem
        (W.apply_mem_toSubmodule (Multiplicative.ofAdd a) hwW) hwW
      rw [hρ w] at hmem
      have hca : algebraMap E K (c a) ≠ 0 := (map_ne_zero _).mpr ha
      exact (W.toSubmodule.smul_mem_iff h1).mp ((W.toSubmodule.smul_mem_iff hca).mp hmem)
  refine ⟨⟨⟨b 0, 0, hv⟩⟩, fun W₁ W₂ h => ?_⟩
  by_contra hne
  rw [not_or] at hne
  have hm : b 0 ∈ (W₁ ⊓ W₂).toSubmodule := by
    rw [Subrepresentation.toSubmodule_inf]
    exact Submodule.mem_inf.mpr ⟨key W₁ hne.1, key W₂ hne.2⟩
  rw [h.inf_eq_bot] at hm
  exact hv ((Submodule.mem_bot K).mp hm)

variable [CharP E 2]

/-- The character `c(m, n) = m + n t` of the Klein four group `ZMod 2 × ZMod 2`. -/
def kleinChar (t : E) : ZMod 2 × ZMod 2 →+ E :=
  AddMonoidHom.coprod (ZMod.castHom (dvd_refl 2) E : ZMod 2 →+ E)
    ((AddMonoidHom.mulRight t).comp (ZMod.castHom (dvd_refl 2) E : ZMod 2 →+ E))

lemma kleinChar_a (t : E) : kleinChar E t (1, 0) = 1 := by
  simp only [kleinChar, AddMonoidHom.coprod_apply, AddMonoidHom.coe_coe, map_one, map_zero,
    add_zero]

lemma kleinChar_b (t : E) : kleinChar E t (0, 1) = t := by
  simp only [kleinChar, AddMonoidHom.coprod_apply, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.mulRight_apply, AddMonoidHom.coe_coe, map_one, map_zero, one_mul, zero_add]

/-- Webb's example: over a field `E` of characteristic 2 and for any `t ∈ E`, the representation
of `C₂ × C₂` with `a ↦ [[1, 1], [0, 1]]`, `b ↦ [[1, t], [0, 1]]` is absolutely indecomposable. -/
theorem klein_isAbsolutelyIndecomposable (t : E) :
    LinearMap.toMatrix' (transvectionRep E (kleinChar E t) (.ofAdd (1, 0))) = !![1, 1; 0, 1] ∧
    LinearMap.toMatrix' (transvectionRep E (kleinChar E t) (.ofAdd (0, 1))) = !![1, t; 0, 1] ∧
    (transvectionRep E (kleinChar E t)).IsAbsolutelyIndecomposable := by
  refine ⟨?_, ?_, transvectionRep_isAbsolutelyIndecomposable E _ (1, 0) (by
    rw [kleinChar_a]; exact one_ne_zero)⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, transvectionRep_ofAdd, kleinChar_a, nilp]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, transvectionRep_ofAdd, kleinChar_b, nilp]

end Transvection

section Rotation

/-- The quarter-turn `R(x₀, x₁) = (-x₁, x₀)` of `ℝ²`. -/
def rot : Module.End ℝ (Fin 2 → ℝ) where
  toFun x := ![-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp

lemma rot_mul_rot : rot * rot = -1 :=
  LinearMap.ext fun x => funext fun i => by fin_cases i <;> simp [rot]

lemma rot_single_zero : rot (Pi.single 0 1) = Pi.single 1 1 :=
  funext fun i => by fin_cases i <;> simp [rot]

lemma rot_single_one : rot (Pi.single 1 1) = -Pi.single 0 1 :=
  funext fun i => by fin_cases i <;> simp [rot]

/-- `R` as a unit, with inverse `-R`. -/
def rotUnit : (Module.End ℝ (Fin 2 → ℝ))ˣ :=
  ⟨rot, -rot, LinearMap.ext fun x => funext fun i => by fin_cases i <;> simp [rot],
    LinearMap.ext fun x => funext fun i => by fin_cases i <;> simp [rot]⟩

/-- The representation `n ↦ Rⁿ` of `ℤ` on `ℝ²`. -/
def rotRep : Representation ℝ (Multiplicative ℤ) (Fin 2 → ℝ) :=
  (Units.coeHom _).comp (zpowersHom _ rotUnit)

/-- The quarter-turn representation of `ℤ` on `ℝ²` is not absolutely indecomposable: over `ℂ` it
is the direct sum of the `i`- and `-i`-eigenlines of `R`. -/
theorem not_isAbsolutelyIndecomposable_rotRep : ¬ rotRep.IsAbsolutelyIndecomposable := by
  intro h
  obtain ⟨-, hdec⟩ := h ℂ
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin 2) ℂ (ℂ ⊗[ℝ] (Fin 2 → ℝ)), ∀ i, b i = 1 ⊗ₜ Pi.single i 1 :=
    ⟨(Pi.basisFun ℝ (Fin 2)).baseChange ℂ, fun i => by simp⟩
  have hS0 : rot.baseChange ℂ (b 0) = b 1 := by
    rw [hb, hb, LinearMap.baseChange_tmul, rot_single_zero]
  have hS1 : rot.baseChange ℂ (b 1) = -b 0 := by
    rw [hb, hb, LinearMap.baseChange_tmul, rot_single_one, TensorProduct.tmul_neg]
  have hSS : ∀ x, rot.baseChange ℂ (rot.baseChange ℂ x) = -x := by
    have hmul : rot.baseChange ℂ * rot.baseChange ℂ = -1 :=
      b.ext fun i => by fin_cases i <;> simp [hS0, hS1]
    intro x
    simpa using LinearMap.congr_fun hmul x
  have hcomm : ∀ (g : Multiplicative ℤ) x, rotRep.baseChange ℂ g (rot.baseChange ℂ x) =
      rot.baseChange ℂ (rotRep.baseChange ℂ g x) := by
    intro g x
    have hc : Commute rot (rotRep g) := ((Commute.refl rotUnit).zpow_right g.toAdd).units_val
    have := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f.baseChange ℂ x) hc.eq
    simpa [LinearMap.baseChange_mul] using this.symm
  let W : ℂ → Subrepresentation (rotRep.baseChange ℂ) := fun μ =>
    ⟨Module.End.eigenspace (rot.baseChange ℂ) μ, fun g v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [← hcomm, hv, map_smul]⟩
  have hcompl : IsCompl (W I) (W (-I)) := by
    apply isCompl_of_toSubmodule
    show IsCompl (Module.End.eigenspace (rot.baseChange ℂ) I)
      (Module.End.eigenspace (rot.baseChange ℂ) (-I))
    constructor
    · rw [Submodule.disjoint_def]
      intro x h1 h2
      rw [Module.End.mem_eigenspace_iff] at h1 h2
      have h3 : I • x = -(I • x) := by rw [← neg_smul, ← h1, ← h2]
      have h4 : (2 * I) • x = 0 := by
        rw [two_mul, add_smul]
        exact eq_neg_iff_add_eq_zero.mp h3
      exact (smul_eq_zero.mp h4).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
    · rw [Submodule.codisjoint_iff_exists_add_eq]
      intro x
      refine ⟨(2 : ℂ)⁻¹ • (x - I • rot.baseChange ℂ x), (2 : ℂ)⁻¹ • (x + I • rot.baseChange ℂ x),
        Submodule.smul_mem _ _ ?_, Submodule.smul_mem _ _ ?_, ?_⟩
      · rw [Module.End.mem_eigenspace_iff]
        simp only [map_sub, map_smul, hSS, smul_sub, smul_neg, smul_smul, I_mul_I, neg_smul,
          one_smul]
        abel
      · rw [Module.End.mem_eigenspace_iff]
        simp only [map_add, map_smul, hSS, smul_add, smul_neg, smul_smul, neg_mul, I_mul_I,
          neg_neg, neg_smul, one_smul]
        abel
      · rw [← smul_add, show x - I • rot.baseChange ℂ x + (x + I • rot.baseChange ℂ x) =
          (2 : ℂ) • x by rw [two_smul]; abel, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rcases hdec _ _ hcompl with h1 | h1
  · have hmem : b 0 - I • b 1 ∈ (W I).toSubmodule := by
      show _ ∈ Module.End.eigenspace (rot.baseChange ℂ) I
      rw [Module.End.mem_eigenspace_iff]
      simp only [map_sub, map_smul, hS0, hS1, smul_sub, smul_neg, smul_smul, I_mul_I, neg_smul,
        one_smul]
      abel
    rw [h1] at hmem
    have := congrArg (fun x => b.repr x 0) ((Submodule.mem_bot ℂ).mp hmem)
    simp at this
  · have hmem : b 0 + I • b 1 ∈ (W (-I)).toSubmodule := by
      show _ ∈ Module.End.eigenspace (rot.baseChange ℂ) (-I)
      rw [Module.End.mem_eigenspace_iff]
      simp only [map_add, map_smul, hS0, hS1, smul_add, smul_neg, smul_smul, neg_mul, I_mul_I,
        neg_neg, neg_smul, one_smul]
      abel
    rw [h1] at hmem
    have := congrArg (fun x => b.repr x 0) ((Submodule.mem_bot ℂ).mp hmem)
    simp at this

end Rotation

section Indecomposable

open CategoryTheory CategoryTheory.Limits

universe u

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- Complementary subrepresentations have complementary underlying submodules. -/
lemma toSubmodule_isCompl {W₁ W₂ : Subrepresentation ρ} (h : IsCompl W₁ W₂) :
    IsCompl W₁.toSubmodule W₂.toSubmodule := by
  constructor
  · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, h.inf_eq_bot]
    rfl
  · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, h.sup_eq_top]
    rfl

/-- The inclusion of a subrepresentation, as an intertwining map. -/
def subtypeHom (W : Subrepresentation ρ) : W.toRepresentation.IntertwiningMap ρ where
  toLinearMap := W.toSubmodule.subtype
  isIntertwining' _ := rfl

/-- The projection onto `W₁` along a complementary `W₂`, as an intertwining map. -/
def projHom (W₁ W₂ : Subrepresentation ρ) (h : IsCompl W₁.toSubmodule W₂.toSubmodule) :
    ρ.IntertwiningMap W₁.toRepresentation where
  toLinearMap := W₁.toSubmodule.projectionOnto W₂.toSubmodule h
  isIntertwining' g := by
    ext v
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top (x := v))
    simp [Subrepresentation.toRepresentation,
      Submodule.projectionOnto_apply_of_mem_left h (W₁.apply_mem_toSubmodule g ha),
      (Submodule.projectionOnto_apply_eq_zero_iff h).mpr (W₂.apply_mem_toSubmodule g hb),
      Submodule.projectionOnto_apply_of_mem_left h ha,
      (Submodule.projectionOnto_apply_eq_zero_iff h).mpr hb]

/-- For `k`, `G`, `V` in one universe and `G` a group, `Representation.IsIndecomposable` agrees
with Mathlib's `CategoryTheory.Indecomposable` for the object `Rep.of ρ` of `Rep k G`. -/
theorem isIndecomposable_iff_indecomposable {k G V : Type u} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) :
    ρ.IsIndecomposable ↔ Indecomposable (Rep.of ρ) := by
  constructor
  · rintro ⟨hV, hρ⟩
    refine ⟨fun h => ?_, fun Y Z i => ?_⟩
    · rw [Rep.isZero_iff] at h
      exact not_subsingleton V h
    let e : Rep.of ρ ⟶ Rep.of ρ := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
    let e' : Rep.of ρ ⟶ Rep.of ρ := i.hom ≫ biprod.snd ≫ biprod.inr ≫ i.inv
    have he : ∀ v, e.hom (e.hom v) = e.hom v := fun v => by
      have : e ≫ e = e := by simp [e]
      simpa using congrArg (fun φ : Rep.of ρ ⟶ Rep.of ρ => φ.hom v) this
    have he' : ∀ v, e.hom (e'.hom v) = 0 := fun v => by
      have : e' ≫ e = 0 := by simp [e, e']
      simpa using congrArg (fun φ : Rep.of ρ ⟶ Rep.of ρ => φ.hom v) this
    have hidem : IsIdempotentElem e.hom.toLinearMap := LinearMap.ext he
    rcases hρ e.hom.range e.hom.ker
      (isCompl_of_toSubmodule (LinearMap.IsIdempotentElem.isCompl hidem)) with h | h
    · left
      have h0 : e = 0 := by
        ext v
        have hv : e.hom v ∈ (e.hom.range).toSubmodule := ⟨v, rfl⟩
        rw [h] at hv
        exact (Submodule.mem_bot k).mp hv
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 Y = biprod.inl ≫ i.inv ≫ e ≫ i.hom ≫ biprod.fst := by simp [e]
        _ = 0 := by rw [h0]; simp
    · right
      have h0 : e' = 0 := by
        ext v
        have hv : e'.hom v ∈ (e.hom.ker).toSubmodule := he' v
        rw [h] at hv
        exact (Submodule.mem_bot k).mp hv
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 Z = biprod.inr ≫ i.inv ≫ e' ≫ i.hom ≫ biprod.snd := by simp [e']
        _ = 0 := by rw [h0]; simp
  · rintro ⟨hX, hI⟩
    refine ⟨?_, fun W₁ W₂ h => ?_⟩
    · rw [Rep.isZero_iff] at hX
      exact not_subsingleton_iff_nontrivial.mp hX
    have h' := toSubmodule_isCompl h
    let b : BinaryBicone (Rep.of W₁.toRepresentation) (Rep.of W₂.toRepresentation) :=
      { pt := Rep.of ρ
        fst := Rep.ofHom (projHom W₁ W₂ h')
        snd := Rep.ofHom (projHom W₂ W₁ h'.symm)
        inl := Rep.ofHom (subtypeHom W₁)
        inr := Rep.ofHom (subtypeHom W₂)
        inl_fst := by
          ext x
          simp [subtypeHom, projHom]
        inl_snd := by
          ext x
          simp [subtypeHom, projHom]
        inr_fst := by
          ext x
          simp [subtypeHom, projHom]
        inr_snd := by
          ext x
          simp [subtypeHom, projHom] }
    have htotal : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
      ext v
      exact Submodule.projection_add_projection_eq_self h' v
    rcases hI _ _ (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b htotal)) with hz | hz
    · left
      rw [Rep.isZero_iff] at hz
      exact Subrepresentation.toSubmodule_injective (Submodule.eq_bot_of_subsingleton)
    · right
      rw [Rep.isZero_iff] at hz
      exact Subrepresentation.toSubmodule_injective (Submodule.eq_bot_of_subsingleton)

end Indecomposable

end Representation.WedderburnSanity

namespace MonoidAlgebra.WedderburnSanity

open MonoidAlgebra

/-- `*` sends `r g` to `r g⁻¹`. -/
theorem invOpAlgEquiv_single {k G : Type*} [CommSemiring k] [Group G] (g : G) (r : k) :
    (invOpAlgEquiv k G (single g r)).unop = single g⁻¹ r := by
  simp [invOpAlgEquiv]

/-- `*` is an involution: `x** = x`. -/
theorem invOpAlgEquiv_involutive {k G : Type*} [CommSemiring k] [Group G] (x : k[G]) :
    (invOpAlgEquiv k G (invOpAlgEquiv k G x).unop).unop = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, MulOpposite.unop_add, hf, hg]
  | single g r => rw [invOpAlgEquiv_single, invOpAlgEquiv_single, inv_inv]

/-- `*` is Mathlib's antipode of the Hopf algebra `k[G]`: `(x*).unop = antipode x`. -/
theorem invOpAlgEquiv_unop_eq_antipode {k G : Type*} [CommSemiring k] [Group G] (x : k[G]) :
    (invOpAlgEquiv k G x).unop = HopfAlgebra.antipode k x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, MulOpposite.unop_add, hf, hg]
  | single g r => simp [invOpAlgEquiv, MonoidAlgebra.antipode_single]

/-- In `ℚ[C₃]` the generator `g` is not fixed by `*`: `g* = g⁻¹ ≠ g`. -/
theorem invOpAlgEquiv_of_ne :
    (invOpAlgEquiv ℚ (Multiplicative (ZMod 3)) (of ℚ _ (.ofAdd 1))).unop ≠ of ℚ _ (.ofAdd 1) := by
  rw [of_apply, invOpAlgEquiv_single, Ne, single_left_inj one_ne_zero]
  decide

end MonoidAlgebra.WedderburnSanity

namespace SumSwap.WedderburnSanity

open SumSwap

variable (T : Type*) {M I J : Type*} [CommRing T] [AddCommGroup M] [Module T M] (e : I ≃ J ⊕ J)

/-- `Δ` lands in the `ι`-invariants: `ι (Δ z) = Δ z`. -/
theorem involution_diag (z : J → M) : involution T M e (diag T M e z) = diag T M e z := by
  funext σ
  rcases h : e σ with γ | γ <;> simp [involution, diag, h]

/-- `Δ⁻` lands in the `ι`-anti-invariants: `ι (Δ⁻ z) = -Δ⁻ z`. -/
theorem involution_antiDiag (z : J → M) :
    involution T M e (antiDiag T M e z) = -antiDiag T M e z := by
  funext σ
  rcases h : e σ with γ | γ <;> simp [involution, antiDiag, h]

variable [Invertible (2 : T)]

/-- The decomposition identifies `Δ x` with `(x, 0)` and `Δ⁻ y` with `(0, y)`. -/
theorem decomposition_diag_antiDiag (x y : J → M) :
    decomposition T M e (diag T M e x) = (x, 0) ∧
      decomposition T M e (antiDiag T M e y) = (0, y) := by
  have hs : ∀ a c : J → M, (decomposition T M e).symm (a, c) = diag T M e a + antiDiag T M e c :=
    fun _ _ => rfl
  constructor
  · have := (decomposition T M e).apply_symm_apply (x, 0)
    rwa [hs, map_zero, add_zero] at this
  · have := (decomposition T M e).apply_symm_apply (0, y)
    rwa [hs, map_zero, zero_add] at this

/-- `Δf` restricts to `f` on both summands: `Δf (Δ z) = Δ (f z)` and `Δf (Δ⁻ z) = Δ⁻ (f z)`. -/
theorem diagEndo_diag_antiDiag (f : Module.End T (J → M)) (z : J → M) :
    diagEndo T M e f (diag T M e z) = diag T M e (f z) ∧
      diagEndo T M e f (antiDiag T M e z) = antiDiag T M e (f z) := by
  have hs : ∀ a c : J → M, (decomposition T M e).symm (a, c) = diag T M e a + antiDiag T M e c :=
    fun _ _ => rfl
  constructor
  · simp only [diagEndo, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      (decomposition_diag_antiDiag T e z z).1, LinearMap.prodMap_apply, map_zero, hs, add_zero]
  · simp only [diagEndo, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      (decomposition_diag_antiDiag T e z z).2, LinearMap.prodMap_apply, map_zero, hs, zero_add]

end SumSwap.WedderburnSanity
