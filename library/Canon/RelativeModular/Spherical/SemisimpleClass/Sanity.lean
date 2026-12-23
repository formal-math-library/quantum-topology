/-
Tests of semisimple classes of objects.
-/
import Canon.Lemmas.CGP.Scalars
import Canon.Lemmas.FurtherTheory.Orbifold.UnitScalars
import Canon.Lemmas.FurtherTheory.RelativeModular.ConjugateLines
import Canon.Lemmas.FurtherTheory.RelativeModular.IntegerLines
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.EndomorphismLaw
import Canon.Lemmas.ModifiedTrace.ScalarModule
import Canon.Lemmas.QuantumGroup.UnrolledSemisimple
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.RelativeModular.CyclicTwoBrick
import Canon.Lemmas.RelativeModular.ShiftedLine
import Canon.ModifiedTrace.Sanity
import Canon.RelativeModular.Spherical.SemisimpleClass
import Canon.RelativeModular.Spherical.SemisimpleClass.Witnesses.Modules
import Canon.TensorCat.Basic

/-!
# Tests of `FurtherTheory.IsSemisimpleClass`

* The source's notion: in a monoidal category with additive tensor product, whose scalars are the
  endomorphisms of the unit object.
* The ground ring: complex vector spaces are no semisimple class over the real numbers, and complex
  lines are none when the scalars act on some of them by their conjugates.
* Over a field a simple object may be asked to have an endomorphism algebra of dimension one.
* Examples of the source's kind: the weight modules of the unrolled quantum group of `sl(2)` whose
  degree is not the class of an integer; those of the degree of `r` are no semisimple class.
* Value: the vector spaces whose dimension lies in a given set, the zero space among them.
* Examples: every class of one-dimensional vector spaces, which may be isomorphic and not equal;
  every class of lines indexed by the integers, though there are infinitely many of them.
* Value: two lines with an odd morphism between them do not lie in a semisimple class together.
* Non-example: the representations of the group of order two in characteristic two.
* Ground rings that are no field: the modules killed by a maximal ideal form a semisimple class, and
  the cyclic modules do so when each element of the ring is zero or invertible.
* All objects of an abelian monoidal category over an algebraically closed field, with
  finite-dimensional spaces of morphisms, are a semisimple class exactly when the category is
  semisimple, `TensorCat.IsSemisimple`.
* Properties: Schur's lemma, non-zero morphisms from a simple object split, a class of simple
  objects is semisimple when those that are not isomorphic have no non-zero morphism.
-/

namespace FurtherTheory.SemisimpleClassSanity

open CategoryTheory CategoryTheory.Limits IntegerLines ModifiedTrace.ScalarModule MonoidalCategory
open Supplements (exists_ringEquiv_end isSemisimpleClass_iff_isSimple)
open Supplements.SemisimpleClass

noncomputable section

section GroundRing

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Property. The source's notion: let the ring `k` be that of the endomorphisms of the unit object,
acting by the tensor product, and let `S` be the class of the objects whose endomorphisms all come
from the identity in this way. A class is semisimple exactly when each of its objects is a direct
sum, with inclusions `α` and projections `β`, of finitely many objects that lie in it and in `S`,
and two objects of this kind that are not isomorphic have no non-zero morphism between them. -/
theorem isSemisimpleClass_iff_of_ringEquiv {k : Type w} [CommRing k] [Linear k C]
    (e : k ≃+* End (𝟙_ C))
    (he : ∀ (a : k) {V W : C} (f : V ⟶ W), a • f = (λ_ V).inv ≫ (e a ⊗ₘ f) ≫ (λ_ W).hom)
    (D S : ObjectProperty C)
    (hS : ∀ V, S V ↔ ∀ f : V ⟶ V, ∃ a : 𝟙_ C ⟶ 𝟙_ C, (λ_ V).inv ≫ (a ⊗ₘ 𝟙 V) ≫ (λ_ V).hom = f) :
    IsSemisimpleClass k D ↔
      (∀ V, D V → ∃ (n : ℕ) (W : Fin n → C) (α : ∀ i, W i ⟶ V) (β : ∀ i, V ⟶ W i),
        (∀ i, α i ≫ β i = 𝟙 (W i)) ∧ (∀ i j, i ≠ j → α i ≫ β j = 0) ∧ ∑ i, β i ≫ α i = 𝟙 V ∧
          ∀ i, D (W i) ∧ S (W i)) ∧
      ∀ V W, D V → D W → S V → S W → IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 := by
  have h (V : C) : Submodule.span k {𝟙 V} = ⊤ ↔ S V := by
    rw [Submodule.span_singleton_eq_top_iff, hS]
    refine forall_congr' fun f => e.toEquiv.exists_congr fun a => ?_
    rw [he]
    rfl
  constructor
  · rintro ⟨-, h₁, h₂⟩
    refine ⟨fun V hV => ?_, fun V W hV hW hsV hsW => h₂ V W hV hW ((h V).2 hsV) ((h W).2 hsW)⟩
    obtain ⟨n, W, b, rfl, ⟨hb⟩, hW⟩ := h₁ V hV
    exact ⟨n, W, b.ι, b.π, fun i => by simp, fun i j hij => by simp [b.ι_π, hij],
      IsBilimit.total hb, fun i => ⟨(hW i).1, (h _).1 (hW i).2⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨e, he⟩, fun V hV => ?_,
      fun V W hV hW hsV hsW => h₂ V W hV hW ((h V).1 hsV) ((h W).1 hsW)⟩
    obtain ⟨n, W, α, β, hi, hij, ht, hW⟩ := h₁ V hV
    let b : Bicone W :=
      { pt := V
        π := β
        ι := α
        ι_π := fun i j => by
          split_ifs with e
          · subst e
            exact hi i
          · exact hij i j e }
    exact ⟨n, W, b, rfl, ⟨isBilimitOfTotal b ht⟩, fun i => ⟨(hW i).1, (h _).2 (hW i).2⟩⟩

attribute [local instance] UnitScalars.commRing UnitScalars.linear in
/-- Property. The source's notion, with the endomorphisms of the unit object of a monoidal category
with additive tensor product themselves as the scalars: they act on all morphisms by the tensor
product, and `S` is the class of the objects whose endomorphisms all come from the identity in this
way. -/
theorem isSemisimpleClass_groundRing_iff [MonoidalPreadditive C] (D S : ObjectProperty C)
    (hS : ∀ V, S V ↔ ∀ f : V ⟶ V, ∃ a : 𝟙_ C ⟶ 𝟙_ C, (λ_ V).inv ≫ (a ⊗ₘ 𝟙 V) ≫ (λ_ V).hom = f) :
    IsSemisimpleClass (End (𝟙_ C)) D ↔
      (∀ V, D V → ∃ (n : ℕ) (W : Fin n → C) (α : ∀ i, W i ⟶ V) (β : ∀ i, V ⟶ W i),
        (∀ i, α i ≫ β i = 𝟙 (W i)) ∧ (∀ i j, i ≠ j → α i ≫ β j = 0) ∧ ∑ i, β i ≫ α i = 𝟙 V ∧
          ∀ i, D (W i) ∧ S (W i)) ∧
      ∀ V W, D V → D W → S V → S W → IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 := by
  refine isSemisimpleClass_iff_of_ringEquiv (.refl _) (fun a V W f => ?_) D S hS
  change UnitScalars.act a V ≫ f = (λ_ V).inv ≫ (a ⊗ₘ f) ≫ (λ_ W).hom
  simp [UnitScalars.act, tensorHom_def]

/-- Non-example. No class of complex vector spaces is semisimple over the real numbers, which are
not all endomorphisms of the unit object. -/
theorem not_isSemisimpleClass_real (D : ObjectProperty (ModuleCat.{0} ℂ)) :
    ¬IsSemisimpleClass ℝ D := fun ⟨⟨e, _⟩, _, _⟩ => by
  let J : End (𝟙_ (ModuleCat.{0} ℂ)) := Complex.I • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))
  have hJ : J * J = -1 := by
    rw [End.mul_def]
    simp only [J, Linear.comp_smul, smul_smul, Complex.I_mul_I, Category.comp_id]
    exact neg_one_smul ℂ _
  have h := congrArg e.symm hJ
  rw [map_mul, map_neg, map_one] at h
  linarith [mul_self_nonneg (e.symm J)]

/-- Non-example. The ground ring has to act by the tensor product: no class of complex lines is
semisimple when the complex numbers act on some of them by their conjugates. -/
theorem not_isSemisimpleClass_conjugate (D : ObjectProperty ComplexLine) :
    letI := conjugateLinear
    ¬IsSemisimpleClass ℂ D := by
  let _ := conjugateLinear
  intro h
  obtain ⟨e, he⟩ := h.exists_ringEquiv_end
  have h' (n : ℤ) : conj n Complex.I = TensorCat.Pointed.scalar (e Complex.I) := by
    refine Eq.trans ?_
      ((congrArg TensorCat.Pointed.scalar (he Complex.I (𝟙 (⟨n⟩ : ComplexLine)))).trans ?_)
    · change _ = conj n Complex.I * 1
      rw [mul_one]
    · simp
  have h2 := (h' 0).trans (h' 1).symm
  norm_num [conj, Complex.ext_iff] at h2

end GroundRing

section General

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : ObjectProperty C}

/-- Property. When the ground ring is a field a simple object may be asked to have an endomorphism
algebra of dimension one: the zero objects, whose endomorphisms are also the multiples of the
identity, do not matter. -/
theorem isSemisimpleClass_field_iff [MonoidalPreadditive C] [MonoidalLinear k C]
    (hu : ModifiedTrace.IsSimple k (𝟙_ C)) : IsSemisimpleClass k D ↔
    (∀ V : C, D V → ∃ (n : ℕ) (W : Fin n → C) (b : Bicone W),
      b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, D (W i) ∧ ModifiedTrace.IsSimple k (W i)) ∧
    ∀ V W : C, D V → D W → ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W →
      IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 :=
  isSemisimpleClass_iff_isSimple hu

/-- Property. A class of simple objects is semisimple exactly when two of them that are not
isomorphic have no non-zero morphism between them. -/
theorem isSemisimpleClass_iff_of_isSimple [MonoidalPreadditive C] [MonoidalLinear k C]
    (hu : ModifiedTrace.IsSimple k (𝟙_ C)) (hD : ∀ V, D V → ModifiedTrace.IsSimple k V) :
    IsSemisimpleClass k D ↔
      ∀ V W : C, D V → D W → IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0 := by
  refine ⟨fun h V W hV hW => h.eq_zero_of_isEmpty_iso V W hV hW (hD V hV) (hD W hW), fun h =>
    (isSemisimpleClass_iff_isSimple hu).2 ⟨fun V hV => ?_, fun V W hV hW _ _ => h V W hV hW⟩⟩
  let b : Bicone fun _ : Fin 1 => V :=
    { pt := V
      π := fun _ => 𝟙 V
      ι := fun _ => 𝟙 V
      ι_π := fun i j => by simp [Subsingleton.elim i j] }
  exact ⟨1, _, b, rfl, ⟨isBilimitOfTotal b (by simp [b])⟩, fun _ => ⟨hV, hD V hV⟩⟩

/-- Property. Schur's lemma: a non-zero morphism between simple objects of a semisimple class is an
isomorphism. -/
theorem IsSemisimpleClass.isIso (h : IsSemisimpleClass k D) {V W : C} (hV : D V) (hW : D W)
    (hsV : ModifiedTrace.IsSimple k V) (hsW : ModifiedTrace.IsSimple k W) {f : V ⟶ W}
    (hf : f ≠ 0) : IsIso f :=
  h.isIso_of_ne_zero hV hW hsV hsW hf

/-- Property. A non-zero morphism from a simple object of a semisimple class to an object of the
class splits. -/
theorem IsSemisimpleClass.exists_retraction (h : IsSemisimpleClass k D) {V P : C} (hV : D V)
    (hs : ModifiedTrace.IsSimple k V) (hP : D P) {f : V ⟶ P} (hf : f ≠ 0) :
    ∃ g : P ⟶ V, f ≫ g = 𝟙 V :=
  h.exists_comp_eq_id hV hs hP hf

end General

section WeightModules

open QuantumGroup QuantumGroup.UnrolledSl2

/-- Example. The weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)` of a
degree that is not the class of an integer form a semisimple class. -/
theorem isSemisimpleClass_weightModules (r : ℕ) [NeZero r] (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hg : g ∉ Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    IsSemisimpleClass ℂ (WeightModuleB.hasDegree r g) :=
  (isSemisimpleClass_iff_isSimple WeightModuleB.isSimple_tensorUnit).2
    (WeightModuleB.generic_semisimple hg)

/-- Non-example. For `r ≥ 2` the weight modules of the degree of `r` do not form a semisimple class:
the modules `V_(-1)` and `V_1` are simple, and there is a morphism from one to the other that is
neither zero nor an isomorphism. -/
theorem not_isSemisimpleClass_weightModules (r : ℕ) [NeZero r] (hr : 2 ≤ r) :
    ¬IsSemisimpleClass ℂ
      (WeightModuleB.hasDegree r ((r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) := fun h => by
  have h0 : 0 < r := by omega
  let x : (typicalModule r 1).obj.V := Pi.single ⟨1, hr⟩ 1
  have hE : (typicalModule r 1).obj.ρ E x = 0 := by
    refine (highestWeightRep_E_single_succ _ hr).trans ?_
    simp [hwCoeff, CGP.qBrace_cast_self (NeZero.ne r)]
  have hH : (typicalModule r 1).obj.ρ H x = ((-1 : ℂ) + r - 1) • x := by
    refine (highestWeightRep_H_single _ _).trans (congrArg (· • x) ?_)
    push_cast
    ring
  obtain ⟨f, hf⟩ := exists_hom_typicalModule (-1) (typicalModule r 1) hE hH
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact one_ne_zero (α := ℂ) (by simpa [x] using (congrFun (hf ⟨0, h0⟩) ⟨1, hr⟩).symm)
  have hdeg (α : ℂ) (hα : ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = (r : ℂ)) :
      WeightModuleB.hasDegree r ((r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (typicalModule r α) :=
    hα ▸ hasDegree_highestWeightRep _ le_rfl
  have hiso := h.isIso_of_ne_zero
    (hdeg (-1) (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp; ring⟩)))
    (hdeg 1 (by simp)) (WeightModuleB.isSimple_typicalModule _)
    (WeightModuleB.isSimple_typicalModule _) hf0
  -- the last vector of `V_(-1)` is sent to zero
  let u : Fin r := ⟨r - 1, by omega⟩
  have hu : f.hom.1 (Pi.single u 1) = 0 := by
    have hx : x = (typicalModule r 1).obj.ρ F (Pi.single ⟨0, h0⟩ 1) :=
      (highestWeightRep_F_single _ hr).symm
    rw [hf, hx, ← Module.End.mul_apply, ← pow_succ, show (u : ℕ) + 1 = r by simp only [u]; omega,
      WeightModuleB.F_pow]
    rfl
  have h1 : (inv f).hom.1 (f.hom.1 (Pi.single u 1)) = (Pi.single u 1 : Fin r → ℂ) :=
    LinearMap.congr_fun (congrArg (fun g => g.hom.1) (IsIso.hom_inv_id f)) (Pi.single u 1)
  rw [hu, map_zero] at h1
  have h2 : (Pi.single u 1 : Fin r → ℂ) u = 0 := (congrFun h1 u).symm
  simp at h2

end WeightModules

section VectorSpaces

/-- Value. The vector spaces over the rationals whose dimension lies in a set `S` of natural numbers
form a semisimple class exactly when `S` contains `1` or no number but `0`: the zero space is an
empty direct sum, and the summands have to lie in the class. -/
theorem isSemisimpleClass_finrank_iff (S : Set ℕ) :
    (IsSemisimpleClass ℚ fun V : ModuleCat.{0} ℚ =>
      Module.Finite ℚ V ∧ Module.finrank ℚ V ∈ S) ↔ 1 ∈ S ∨ S ⊆ {0} := by
  constructor
  · refine fun h => or_iff_not_imp_right.2 fun hS => ?_
    obtain ⟨n, hn, hn0⟩ := Set.not_subset.1 hS
    obtain ⟨m, W, b, hb, ⟨hl⟩, hW⟩ := h.exists_bicone (ModuleCat.of ℚ (Fin n → ℚ))
      ⟨inferInstanceAs (Module.Finite ℚ (Fin n → ℚ)), by simpa using hn⟩
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i⟩⟩
    · have h0 : 𝟙 b.pt = 0 := by rw [← IsBilimit.total hl, Finset.univ_eq_empty, Finset.sum_empty]
      rw [hb] at h0
      have h1 := congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0)
        (1 : Fin n → ℚ)) ⟨0, Nat.pos_of_ne_zero hn0⟩
      exact absurd h1 (one_ne_zero (α := ℚ))
    · exact finrank_eq_one_of_isSimple (hW i).2 ▸ (hW i).1.2
  · refine fun hS => (isSemisimpleClass_iff_isSimple (bijective_smul_id_tensorUnit ℚ)).2
      ⟨fun V hV => ?_, fun V W hV hW hsV hsW he f => ?_⟩
    · have := hV.1
      refine ⟨_, _, biconeOfEquiv (Module.finBasis ℚ V).equivFun, rfl,
        nonempty_isBilimit_biconeOfEquiv _, fun i =>
          ⟨⟨inferInstanceAs (Module.Finite ℚ ℚ), ?_⟩, isSimple_self⟩⟩
      have h1 : Module.finrank ℚ ℚ ∈ S := by
        rw [Module.finrank_self]
        exact hS.resolve_right fun h => (Fin.pos i).ne' (h hV.2)
      exact h1
    · have := hV.1
      have := hW.1
      exact he.elim (LinearEquiv.ofFinrankEq V W ((finrank_eq_one_of_isSimple hsV).trans
        (finrank_eq_one_of_isSimple hsW).symm)).toModuleIso

/-- Example. Isomorphic simple objects need not be equal: every class of one-dimensional vector
spaces over the rationals is semisimple. -/
theorem isSemisimpleClass_of_finrank_eq_one (D : ObjectProperty (ModuleCat.{0} ℚ))
    (hD : ∀ V, D V → Module.finrank ℚ V = 1) : IsSemisimpleClass ℚ D := by
  have e (V : ModuleCat.{0} ℚ) (hV : D V) : Nonempty (ModuleCat.of ℚ ℚ ≅ V) := by
    have := Module.finite_of_finrank_eq_succ (hD V hV)
    have h := (Module.finrank_self ℚ).trans (hD V hV).symm
    exact ⟨(LinearEquiv.ofFinrankEq ℚ V h).toModuleIso⟩
  exact (isSemisimpleClass_iff_of_isSimple (bijective_smul_id_tensorUnit ℚ)
    fun V hV => ModifiedTrace.isSimple_of_iso (e V hV).some isSimple_self).2
    fun V W hV hW he => he.elim ((e V hV).some.symm ≪≫ (e W hW).some)

end VectorSpaces

section Lines

/-- Example. Every class of lines indexed by the integers is semisimple; there are infinitely many
of them. -/
theorem isSemisimpleClass_line (D : ObjectProperty Line) : IsSemisimpleClass ℚ D :=
  (isSemisimpleClass_iff_of_isSimple (TensorCat.Pointed.isSimple _)
    fun V _ => TensorCat.Pointed.isSimple V).2
    fun _ _ _ _ he f => TensorCat.Pointed.eq_zero_of_deg_ne f fun h =>
      he.false (TensorCat.Pointed.isoOfUnit 1 h)

/-- Value. Two lines with an odd morphism of square zero between them are simple and not isomorphic:
a class of them is semisimple exactly when it leaves out one of the two. -/
theorem isSemisimpleClass_shiftedLine_iff (D : ObjectProperty RelativeModular.ShiftedLine) :
    IsSemisimpleClass ℚ D ↔ ∃ V, ¬D V := by
  refine (isSemisimpleClass_iff_of_isSimple (RelativeModular.ShiftedLine.isSimple _) fun V _ =>
    RelativeModular.ShiftedLine.isSimple V).trans ⟨fun h => ?_, fun ⟨U, hU⟩ V W hV hW he => ?_⟩
  · by_contra! hD
    exact RelativeModular.ShiftedLine.shift_ne_zero
      (h _ _ (hD _) (hD _) RelativeModular.ShiftedLine.isEmpty_iso _)
  · have hne {V : RelativeModular.ShiftedLine} (hV : D V) : V.deg ≠ U.deg := fun h => by
      have hVU : V = U := congrArg RelativeModular.ShiftedLine.mk h
      exact hU (hVU ▸ hV)
    exact he.elim (RelativeModular.ShiftedLine.isoOfEq
      ((by decide : ∀ a b c : ZMod 2, a ≠ c → b ≠ c → a = b) _ _ _ (hne hV) (hne hW)))

end Lines

section Rings

variable {R : Type} [CommRing R]

/-- Example. The ground ring need not be a field: the finitely generated modules over a commutative
ring that are killed by a maximal ideal form a semisimple class. -/
theorem isSemisimpleClass_killed {m : Ideal R} (hm : m.IsMaximal) :
    IsSemisimpleClass R fun V : ModuleCat.{0} R =>
      Module.Finite R V ∧ ∀ a ∈ m, ∀ x : V, a • x = 0 := by
  refine ⟨exists_ringEquiv_end (bijective_smul_id_tensorUnit R), fun V hV => ?_, fun V W hV hW hsV hsW he f => ?_⟩
  · have := hV.1
    obtain ⟨n, b, hb, hl⟩ := exists_bicone_quotient hm hV.2
    refine ⟨n, _, b, hb, hl, fun _ => ⟨⟨inferInstanceAs (Module.Finite R (R ⧸ m)),
      fun a ha x => ?_⟩, span_id_of_cyclic ⟨(1 : R ⧸ m), exists_smul_one_eq m⟩⟩⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2 (m.mul_mem_right y ha)
  · by_contra hf
    exact he.elim (nonempty_iso_of_ne_zero hm hV.2 hW.2 hsV hsW hf).some

/-- Value. The cyclic modules over a commutative ring form a semisimple class exactly when every
element of the ring is zero or invertible. -/
theorem isSemisimpleClass_cyclic_iff :
    (IsSemisimpleClass R fun V : ModuleCat.{0} R => ∃ v : V, ∀ w, ∃ a : R, a • v = w) ↔
      ∀ a : R, a = 0 ∨ IsUnit a := by
  constructor
  · refine fun h a => or_iff_not_imp_right.2 fun ha => ?_
    let q : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ Ideal.span {a}) :=
      ModuleCat.ofHom (Ideal.span {a}).mkQ
    have hR : ∃ v : ModuleCat.of R R, ∀ w, ∃ a : R, a • v = w := ⟨(1 : R), fun w => ⟨w, mul_one w⟩⟩
    have hQ : ∃ v : ModuleCat.of R (R ⧸ Ideal.span {a}), ∀ w, ∃ a : R, a • v = w :=
      ⟨(1 : R ⧸ Ideal.span {a}), exists_smul_one_eq _⟩
    have hq : q ≠ 0 := fun h0 => ha <| Ideal.span_singleton_eq_top.1 <|
      (Ideal.eq_top_iff_one _).2 <| Ideal.Quotient.eq_zero_iff_mem.1
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) (1 : R))
    obtain ⟨e⟩ : Nonempty (ModuleCat.of R R ≅ ModuleCat.of R (R ⧸ Ideal.span {a})) := by
      by_contra he
      exact hq (h.hom_eq_zero _ _ hR hQ (span_id_of_cyclic hR) (span_id_of_cyclic hQ)
        (not_nonempty_iff.1 he) q)
    have h1 : e.toLinearEquiv (a • (1 : R)) = 0 := by
      rw [map_smul]
      exact smul_quotient_eq_zero dvd_rfl _
    simpa using e.toLinearEquiv.map_eq_zero_iff.1 h1
  · intro h
    refine ⟨exists_ringEquiv_end (bijective_smul_id_tensorUnit R), fun V hV => ?_, fun V W hV hW hsV hsW he f => ?_⟩
    · let b : Bicone fun _ : Fin 1 => V :=
        { pt := V
          π := fun _ => 𝟙 V
          ι := fun _ => 𝟙 V
          ι_π := fun i j => by simp [Subsingleton.elim i j] }
      exact ⟨1, _, b, rfl, ⟨isBilimitOfTotal b (by simp [b])⟩, fun _ => ⟨hV, span_id_of_cyclic hV⟩⟩
    · by_contra hf
      have : Nontrivial R := by
        by_contra hR
        have := not_nontrivial_iff_subsingleton.1 hR
        have := Module.subsingleton R W
        exact hf (ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
      have hm : (⊥ : Ideal R).IsMaximal := ⟨bot_ne_top, fun J hJ =>
        let ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ.ne'
        J.eq_top_of_isUnit_mem ha ((h a).resolve_left h0)⟩
      have h0 (U : ModuleCat.{0} R) (a : R) (ha : a ∈ (⊥ : Ideal R)) (x : U) : a • x = 0 := by
        rw [Ideal.mem_bot.1 ha, zero_smul]
      exact he.elim (nonempty_iso_of_ne_zero hm (h0 V) (h0 W) hsV hsW hf).some

end Rings

section Representations

/-- Non-example. The representations of the group of order two over the field with two elements do
not form a semisimple class: the regular one is no direct sum of simple ones. -/
theorem not_isSemisimpleClass_regular :
    ¬IsSemisimpleClass (ZMod 2) (fun _ : RelativeModular.CyclicTwo.Rep => True) := fun h => by
  obtain ⟨n, W, b, hb, hl, hW⟩ := h.exists_bicone RelativeModular.CyclicTwo.regular trivial
  exact RelativeModular.CyclicTwo.not_exists_bicone_regular ⟨n, W, b, hb, hl, fun i => (hW i).2⟩

end Representations

section Abelian

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [∀ X Y : C, Module.Finite k (X ⟶ Y)] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Property. All objects of an abelian monoidal category whose ground ring is an algebraically
closed field and whose spaces of morphisms are finite-dimensional form a semisimple class exactly
when the category is semisimple: every object is a direct sum of finitely many objects without
proper subobjects. -/
theorem isSemisimpleClass_top_iff (hu : ModifiedTrace.IsSimple k (𝟙_ C)) :
    IsSemisimpleClass k (⊤ : ObjectProperty C) ↔ TensorCat.IsSemisimple C := by
  constructor
  · refine fun h => ⟨fun X => ?_⟩
    obtain ⟨n, W, b, rfl, ⟨hl⟩, hW⟩ := h.exists_bicone X trivial
    refine ⟨n, W, b, fun i => ⟨fun {Y} f _ => ⟨fun _ hf => ?_, fun hf => ?_⟩⟩, ⟨hl⟩, ⟨Iso.refl _⟩⟩
    · subst hf
      exact (hW i).2.id_ne_zero ((IsIso.inv_hom_id (0 : Y ⟶ W i)).symm.trans comp_zero)
    · obtain ⟨m, S, c, rfl, ⟨hc⟩, hS⟩ := h.exists_bicone Y trivial
      obtain ⟨j, hj⟩ : ∃ j, c.ι j ≫ f ≠ 0 := by
        by_contra! h0
        refine hf ?_
        rw [← Category.id_comp f, ← IsBilimit.total hc, Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, h0, comp_zero]
      have := h.isIso_of_ne_zero trivial trivial (hS j).2 (hW i).2 hj
      have : IsSplitEpi f := ⟨⟨inv (c.ι j ≫ f) ≫ c.ι j, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩
      exact isIso_of_mono_of_isSplitEpi f
  · intro h
    have hb (V : C) : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S), b.pt = V ∧ Nonempty b.IsBilimit ∧
        ∀ i, Simple (S i) := by
      obtain ⟨n, S, b, hS, ⟨hl⟩, ⟨e⟩⟩ := h.isSemisimpleObject V
      let c : Bicone S :=
        { pt := V
          π := fun i => e.hom ≫ b.π i
          ι := fun i => b.ι i ≫ e.inv
          ι_π := fun i j => by simp [b.ι_π] }
      have hc : ∑ i, c.π i ≫ c.ι i = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        simp [c, Preadditive.comp_sum, Preadditive.sum_comp]
      exact ⟨n, S, c, rfl, ⟨isBilimitOfTotal c (hc.trans (by simp [IsBilimit.total hl, c]))⟩, hS⟩
    have hs (V : C) (hV : ModifiedTrace.IsSimple k V) : Simple V := by
      obtain ⟨n, S, b, hb, ⟨hl⟩, hS⟩ := hb V
      obtain ⟨q, ⟨e⟩⟩ := FurtherTheorems.RelativeSpherical.exists_iso_of_isBilimit hV hl hb
      have := hS q
      exact Simple.of_iso e
    refine (isSemisimpleClass_iff_isSimple hu).2
      ⟨fun V _ => ?_, fun V W _ _ hV hW he f => ?_⟩
    · obtain ⟨n, S, b, hb, hl, hS⟩ := hb V
      exact ⟨n, S, b, hb, hl, fun i => ⟨trivial, have := hS i; ModifiedTrace.isSimple_of_simple _⟩⟩
    · have := hs V hV
      have := hs W hW
      by_contra hf
      have := isIso_of_hom_simple hf
      exact he.false (asIso f)

end Abelian

end

end FurtherTheory.SemisimpleClassSanity
