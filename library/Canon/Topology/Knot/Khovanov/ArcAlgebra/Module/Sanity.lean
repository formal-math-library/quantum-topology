import Canon.Topology.Knot.Khovanov.ArcAlgebra.Module
import Canon.Topology.Knot.Khovanov.ArcAlgebra.Basic.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Canon.Aliases.CategoryH

noncomputable section

open CategoryTheory Limits Set
open scoped TensorProduct DirectSum Classical

namespace Khovanov.ModuleSanity

open ArcAlgebra.Sanity (none0)

/-- The crossingless matching `(0 1)` of `2` points. -/
def arc1 : CrossinglessMatching 1 where
  pair := Fin.rev
  involutive := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide

/-- The crossingless matching `(0 1)(2 3)` of `4` points. -/
def cups2 : CrossinglessMatching 2 where
  pair := (![1, 0, 3, 2] : Fin 4 → Fin 4)
  involutive := fun x => by revert x; decide
  pair_ne := by decide
  noncrossing := by decide

/-- The crossingless matching `(0 3)(1 2)` of `4` points. -/
def nest2 : CrossinglessMatching 2 where
  pair := Fin.rev
  involutive := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide

lemma nest2_ne_cups2 : nest2 ≠ cups2 := fun h =>
  absurd (congrArg (fun c : CrossinglessMatching 2 => c.pair 0) h) (by decide)

instance : Subsingleton (Quotient (arc1.circles arc1)) :=
  ⟨fun x y => Quotient.inductionOn₂ x y fun i j => by
    have h : ∀ k, Relation.EqvGen (fun i j => arc1.pair i = j ∨ arc1.pair i = j) 0 k := by
      intro k
      fin_cases k
      · exact .refl _
      · exact .rel _ _ (Or.inl (by decide))
    exact Quotient.sound (.trans _ _ _ (.symm _ _ (h i)) (h j))⟩

lemma card_arc1 : Fintype.card (Quotient (arc1.circles arc1)) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨Quotient.mk _ 0, fun _ => Subsingleton.elim _ _⟩

lemma one_mem_tensorGrading {ι : Type*} [Fintype ι] :
    (1 : ⨂[ℤ] _ : ι, DualNumber ℤ) ∈ tensorGrading ℤ ι (Fintype.card ι) :=
  Submodule.subset_span ⟨fun _ => 1, fun _ => 1,
    fun _ => by simp [Khovanov.grading, Submodule.mem_span_singleton_self], by simp,
    PiTensorProduct.one_def⟩

lemma eps_mem_tensorGrading {ι : Type*} [Fintype ι] :
    (⨂ₜ[ℤ] _ : ι, (DualNumber.eps : DualNumber ℤ)) ∈
      tensorGrading ℤ ι (-(Fintype.card ι : ℤ)) :=
  Submodule.subset_span ⟨fun _ => DualNumber.eps, fun _ => -1,
    fun _ => by simp [Khovanov.grading, Submodule.mem_span_singleton_self], by simp, rfl⟩

lemma one_ne_zero_tensor {ι : Type*} [Fintype ι] :
    (1 : ⨂[ℤ] _ : ι, DualNumber ℤ) ≠ 0 := by
  intro h
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ ι ℤ).compLinearMap
    fun _ => (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap)) h
  simp [PiTensorProduct.one_def] at this

/-- `H¹ ≅ A{1}`: `1_a ∈ _a(H¹)_a` (`deg 1 = -1`, shifted up by `1`) has degree `0`. -/
theorem one_mem_arcRingGrading :
    ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 1 ∈ arcRingGrading 1 0 := by
  refine Submodule.mem_iSup_of_mem (arc1, arc1) (Submodule.mem_map_of_mem ?_)
  have h := one_mem_tensorGrading (ι := Quotient (arc1.circles arc1))
  rw [card_arc1] at h
  simpa using h

/-- For `H¹ ≅ A{1}`: `X ∈ _a(H¹)_a` (`deg X = 1`, shifted up by `1`) has degree `2`. -/
theorem eps_mem_arcRingGrading :
    ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, DualNumber.eps) ∈
      arcRingGrading 1 2 := by
  refine Submodule.mem_iSup_of_mem (arc1, arc1) (Submodule.mem_map_of_mem ?_)
  have h := eps_mem_tensorGrading (ι := Quotient (arc1.circles arc1))
  rw [card_arc1] at h
  simpa using h

/-- `H⁰ ≅ ℤ`: `H⁰ = _∅(H⁰)_∅ = A^{⊗0}{0}` is `ℤ` in degree `0`:
`1 = 1_∅` has degree `0` and every other degree is zero. -/
theorem arcRingGrading_zero :
    ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0 1 ∈ arcRingGrading 0 0 ∧
      ∀ j ≠ 0, arcRingGrading 0 j = ⊥ := by
  refine ⟨Submodule.mem_iSup_of_mem (none0, none0) (Submodule.mem_map_of_mem ?_),
    fun j hj => ?_⟩
  · have h := one_mem_tensorGrading (ι := Quotient (none0.circles none0))
    rw [Fintype.card_eq_zero] at h
    simpa using h
  · refine iSup_eq_bot.2 fun p => ?_
    have h : tensorGrading ℤ (Quotient (p.2.circles p.1)) ((0 : ℕ) - j) = ⊥ := by
      rw [tensorGrading, Submodule.span_eq_bot]
      rintro t ⟨w, d, -, hd, -⟩
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hd
      omega
    rw [h, Submodule.map_bot]

/-- Degenerate: an `Hⁿ`-module on which `Hⁿ` acts by `0` is the zero module (`1` acts as
`id`). -/
theorem subsingleton_of_act_eq_zero {n : ℕ} (M : ArcModule n) (h : M.act = 0) :
    Subsingleton M.carrier :=
  ⟨fun v w => by rw [← M.act_one v, ← M.act_one w, h]; simp⟩

lemma trace_single_one :
    Khovanov.arcRingTrace 0 (ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0 1) = 1 := by
  rw [← (ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) 1 1).2]
  exact ArcAlgebra.Sanity.trace_one_zero _

/-- `ℤ`-linear: every element of `H⁰` is `r · 1_∅` with `r = Tr(x)`. -/
lemma eq_single_trace (x : ArcRing 0) :
    x = ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0 (Khovanov.arcRingTrace 0 x • 1) := by
  have : LinearMap.id = ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0 ∘ₗ
      (Khovanov.arcRingTrace 0).smulRight 1 := by
    refine DirectSum.linearMap_ext ℤ fun p => PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
    obtain rfl : p = (none0, none0) := Subsingleton.elim _ _
    have hf : PiTensorProduct.tprod ℤ f = 1 := by
      rw [PiTensorProduct.one_def]; congr 1; funext i; exact isEmptyElim i
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, hf]
    change ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0 1 =
      ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0
        (Khovanov.arcRingTrace 0 (ArcAlgebra.single ℤ (DualNumber ℤ) none0 none0 1) • 1)
    rw [trace_single_one, one_smul]
  exact (LinearMap.congr_fun this x)

lemma trace_mul (x y : ArcRing 0) : Khovanov.arcRingTrace 0 (ArcAlgebra.mul (comul ℤ) x y) =
    Khovanov.arcRingTrace 0 x * Khovanov.arcRingTrace 0 y := by
  conv_lhs => rw [eq_single_trace x, eq_single_trace y]
  rw [(ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) _ _).1, map_smul, map_smul, trace_single_one,
    smul_eq_mul, mul_one]

/-- The grading concentrated in degree `0`. -/
def degreeZero (M : Type) [AddCommGroup M] : ℤ → Submodule ℤ M :=
  fun j => if j = 0 then ⊤ else ⊥

lemma isInternal_degreeZero (M : Type) [AddCommGroup M] : DirectSum.IsInternal (degreeZero M) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun j => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [degreeZero]))⟩
  by_cases hj : j = 0
  · subst hj
    have h : ⨆ k, ⨆ (_ : k ≠ 0), degreeZero M k = ⊥ :=
      iSup₂_eq_bot.2 fun k hk => if_neg hk
    rw [h]
    exact disjoint_bot_right
  · rw [show degreeZero M j = ⊥ from if_neg hj]
    exact disjoint_bot_left

/-- A finitely generated abelian group `M` in degree `0`, with `H⁰ = ℤ` acting by multiplication
(through `Tr : H⁰ ≅ ℤ`), as an object of `H⁰-mod`. -/
abbrev scalarModule (M : Type) [AddCommGroup M] [Module.Finite ℤ M] : ArcModule 0 where
  carrier := M
  grading := degreeZero M
  isInternal := isInternal_degreeZero M
  act := LinearMap.lsmul ℤ M ∘ₗ Khovanov.arcRingTrace 0
  act_mul x y v := by
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, trace_mul, mul_smul]
  act_one v := by
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply,
      (ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) 1 1).2, trace_single_one, one_smul]
  act_mem i j x v hx hv := by
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      exact Submodule.smul_mem _ _ hv
    · rw [(arcRingGrading_zero.2 i hi), Submodule.mem_bot] at hx
      simp only [hx, map_zero, LinearMap.zero_apply, zero_mem]
  finite := inferInstance

/-- Agreement: `ℤ` in degree `0` is a nonzero object of `H⁰-mod` (so `Hⁿ-mod` is not reduced
to zero objects). -/
theorem nontrivial_scalarModule_int : Nontrivial (scalarModule ℤ).carrier :=
  inferInstanceAs (Nontrivial ℤ)

/-- The shift `{1}` moves `1 ∈ ℤ` (degree `0`) to degree `1`. -/
theorem one_mem_shift_grading :
    (1 : ℤ) ∈ ((ArcModule.shift 1).obj (scalarModule ℤ)).grading 1 :=
  show (1 : ℤ) ∈ degreeZero ℤ (1 - 1) from by simp [degreeZero]

/-- The zero `Hⁿ`-module. -/
def zeroModule (n : ℕ) : ArcModule n where
  carrier := PUnit
  grading _ := ⊥
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨iSupIndep_def.2 fun _ => disjoint_bot_left,
      eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  act := 0
  act_mul _ _ _ := Subsingleton.elim _ _
  act_one _ := Subsingleton.elim _ _
  act_mem _ _ _ _ _ _ := by simp
  finite := inferInstance

instance (n : ℕ) : Subsingleton (zeroModule n).carrier := inferInstanceAs (Subsingleton PUnit)

instance (n : ℕ) : Projective (zeroModule n) where
  factors f e _ := ⟨0, Subtype.ext (LinearMap.ext fun v => by
    rw [Subsingleton.elim v 0, map_zero, map_zero])⟩

/-- Degenerate: the zero module lies in `HPⁿ-mod`. -/
theorem zero_mem_projArcModule (n : ℕ) : ∃ P : ProjArcModule n, P.obj = zeroModule n :=
  ⟨⟨zeroModule n, inferInstance⟩, rfl⟩

instance : Module.Finite ℤ (ZMod 2) :=
  Module.Finite.of_surjective (Algebra.linearMap ℤ (ZMod 2)) (ZMod.intCast_surjective)

/-- The reduction `ℤ → ℤ/2` as a morphism of `H⁰-mod`. -/
def reduceTwo : scalarModule ℤ ⟶ scalarModule (ZMod 2) :=
  ⟨Algebra.linearMap ℤ (ZMod 2), fun x v => map_smul _ _ _, fun j v hv => by
    by_cases hj : j = 0
    · subst hj; exact Submodule.mem_top
    · change v ∈ degreeZero ℤ j at hv
      rw [show degreeZero ℤ j = ⊥ from if_neg hj, Submodule.mem_bot] at hv
      rw [hv, map_zero]; exact zero_mem _⟩

instance : Epi reduceTwo :=
  ⟨fun g h e => Subtype.ext (LinearMap.ext fun w => by
    obtain ⟨v, hv⟩ := ZMod.intCast_surjective (show ZMod 2 from w)
    subst hv
    exact LinearMap.congr_fun (congrArg Subtype.val e) v)⟩

/-- Non-instance: `ℤ/2` in degree `0` is not projective in `H⁰-mod` (`ℤ → ℤ/2` does not
split), so it is not an object of `HP⁰-mod`. -/
theorem not_projective_scalarModule_zmod : ¬ Projective (scalarModule (ZMod 2)) := fun _ => by
  obtain ⟨s, hs⟩ := Projective.factors (𝟙 _) reduceTwo
  have h1 : (reduceTwo.1 (s.1 (1 : ZMod 2)) : ZMod 2) = 1 :=
    LinearMap.congr_fun (congrArg Subtype.val hs) (1 : ZMod 2)
  have h2 : (2 : ℤ) • s.1 (1 : ZMod 2) = 0 := by
    rw [← map_zsmul]
    exact (congrArg s.1 (by decide : (2 : ℤ) • (1 : ZMod 2) = 0)).trans (map_zero _)
  rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, map_zero] at h1
  exact absurd h1 (by decide)

lemma apply_eq_zero_of_mem {x : ArcRing 2} {p : CrossinglessMatching 2 → CrossinglessMatching 2 ×
    CrossinglessMatching 2} (q : CrossinglessMatching 2 × CrossinglessMatching 2)
    (hq : ∀ b, p b ≠ q)
    (hx : x ∈ ⨆ b, LinearMap.range (ArcAlgebra.single ℤ (DualNumber ℤ) (p b).1 (p b).2)) :
    x q = 0 :=
  Submodule.iSup_induction _ (motive := fun x : ArcRing 2 => x q = 0) hx
    (fun b x hx => by
      obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hx
      exact DirectSum.of_eq_of_ne _ _ _ (hq b).symm)
    (DirectSum.zero_apply _) fun x y hx hy => by rw [DirectSum.add_apply, hx, hy, add_zero]

lemma single_apply_self (b a : CrossinglessMatching 2) :
    (ArcAlgebra.single ℤ (DualNumber ℤ) b a 1) (b, a) ≠ 0 := by
  rw [ArcAlgebra.single, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact one_ne_zero_tensor

/-- `_b(H²)_a ⊆ Pₐ` for `a = (01)(23)`, `b = (03)(12)`. -/
theorem single_mem_leftProjective :
    ArcAlgebra.single ℤ (DualNumber ℤ) nest2 cups2 1 ∈ leftProjective cups2 :=
  Submodule.mem_iSup_of_mem nest2 (LinearMap.mem_range_self _ 1)

/-- Non-instance: `_a(H²)_b ⊄ Pₐ` (it lies in `ₐP`), `a = (01)(23)`, `b = (03)(12)`. -/
theorem single_not_mem_leftProjective :
    ArcAlgebra.single ℤ (DualNumber ℤ) cups2 nest2 1 ∉ leftProjective cups2 := fun h =>
  single_apply_self cups2 nest2 (apply_eq_zero_of_mem (p := fun b => (b, cups2)) _
    (fun _ h => nest2_ne_cups2 (congrArg Prod.snd h).symm) h)

/-- `_a(H²)_b ⊆ ₐP` for `a = (01)(23)`, `b = (03)(12)`. -/
theorem single_mem_rightProjective :
    ArcAlgebra.single ℤ (DualNumber ℤ) cups2 nest2 1 ∈ rightProjective cups2 :=
  Submodule.mem_iSup_of_mem nest2 (LinearMap.mem_range_self _ 1)

/-- Non-instance: `_b(H²)_a ⊄ ₐP` (it lies in `Pₐ`), `a = (01)(23)`, `b = (03)(12)`. -/
theorem single_not_mem_rightProjective :
    ArcAlgebra.single ℤ (DualNumber ℤ) nest2 cups2 1 ∉ rightProjective cups2 := fun h =>
  single_apply_self nest2 cups2 (apply_eq_zero_of_mem (p := fun b => (cups2, b)) _
    (fun _ h => nest2_ne_cups2 (congrArg Prod.fst h).symm) h)

/-- The direct sum `M ⊕ N` in `Hⁿ-mod`: degreewise direct sum, diagonal action. -/
def prodModule {n : ℕ} (M N : ArcModule n) : ArcModule n where
  carrier := M.carrier × N.carrier
  grading j := (M.grading j).prod (N.grading j)
  isInternal := by
    have hM := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    have hN := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 N.isInternal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_def.2 fun j => ?_, eq_top_iff.2 fun v _ => ?_⟩
    · have hle : ⨆ k, ⨆ (_ : k ≠ j), (M.grading k).prod (N.grading k) ≤
          (⨆ k, ⨆ (_ : k ≠ j), M.grading k).prod (⨆ k, ⨆ (_ : k ≠ j), N.grading k) :=
        iSup₂_le fun k hk => Submodule.prod_mono
          (le_iSup₂ (f := fun k (_ : k ≠ j) => M.grading k) k hk)
          (le_iSup₂ (f := fun k (_ : k ≠ j) => N.grading k) k hk)
      refine Disjoint.mono_right hle ?_
      rw [disjoint_iff, Submodule.prod_inf_prod, disjoint_iff.1 (iSupIndep_def.1 hM.1 j),
        disjoint_iff.1 (iSupIndep_def.1 hN.1 j), Submodule.prod_bot]
    · rw [show v = (v.1, 0) + (0, v.2) by simp]
      refine add_mem ?_ ?_
      · have h := Submodule.mem_map_of_mem (f := LinearMap.inl ℤ M.carrier N.carrier)
          (show v.1 ∈ ⨆ k, M.grading k from hM.2 ▸ Submodule.mem_top)
        rw [Submodule.map_iSup] at h
        refine (iSup_mono fun k => ?_ :
          ⨆ k, (M.grading k).map (LinearMap.inl ℤ M.carrier N.carrier) ≤
            ⨆ k, (M.grading k).prod (N.grading k)) h
        rw [Submodule.map_inl]
        exact Submodule.prod_mono le_rfl bot_le
      · have h := Submodule.mem_map_of_mem (f := LinearMap.inr ℤ M.carrier N.carrier)
          (show v.2 ∈ ⨆ k, N.grading k from hN.2 ▸ Submodule.mem_top)
        rw [Submodule.map_iSup] at h
        refine (iSup_mono fun k => ?_ :
          ⨆ k, (N.grading k).map (LinearMap.inr ℤ M.carrier N.carrier) ≤
            ⨆ k, (M.grading k).prod (N.grading k)) h
        rw [Submodule.map_inr]
        exact Submodule.prod_mono bot_le le_rfl
  act := LinearMap.mk₂ ℤ (fun x v => (M.act x v.1, N.act x v.2)) (by simp) (by simp) (by simp)
    (by simp)
  act_mul x y v := Prod.ext (M.act_mul x y v.1) (N.act_mul x y v.2)
  act_one v := Prod.ext (M.act_one v.1) (N.act_one v.2)
  act_mem i j x v hx hv := ⟨M.act_mem i j x v.1 hx hv.1, N.act_mem i j x v.2 hx hv.2⟩
  finite := by have := M.finite; have := N.finite; infer_instance

/-- The biproduct bicone of `M ⊕ N` in `Hⁿ-mod`. -/
def prodBicone {n : ℕ} (M N : ArcModule n) : BinaryBicone M N where
  pt := prodModule M N
  fst := ⟨LinearMap.fst ℤ _ _, fun _ _ => rfl, fun _ _ hv => hv.1⟩
  snd := ⟨LinearMap.snd ℤ _ _, fun _ _ => rfl, fun _ _ hv => hv.2⟩
  inl := ⟨LinearMap.inl ℤ _ _, fun x _ => Prod.ext rfl (map_zero (N.act x)).symm,
    fun _ _ hv => ⟨hv, zero_mem _⟩⟩
  inr := ⟨LinearMap.inr ℤ _ _, fun x _ => Prod.ext (map_zero (M.act x)).symm rfl,
    fun _ _ hv => ⟨zero_mem _, hv⟩⟩
  inl_fst := Subtype.ext (LinearMap.ext fun _ => rfl)
  inl_snd := Subtype.ext (LinearMap.ext fun _ => rfl)
  inr_fst := Subtype.ext (LinearMap.ext fun _ => rfl)
  inr_snd := Subtype.ext (LinearMap.ext fun _ => rfl)

instance {n : ℕ} : HasBinaryBiproducts (ArcModule n) :=
  ⟨fun M N => hasBinaryBiproduct_of_total (prodBicone M N)
    (Subtype.ext (LinearMap.ext fun v => Prod.ext (add_zero v.1) (zero_add v.2)))⟩

instance {n : ℕ} : HasZeroObject (ArcModule n) :=
  ⟨⟨zeroModule n, (IsZero.iff_id_eq_zero _).2
    (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))⟩⟩

/-- A hypothesis of `Dⁿ` holds: `Hⁿ-mod` has finite products (degreewise direct sums). -/
theorem hasFiniteProducts_arcModule (n : ℕ) : HasFiniteProducts (ArcModule n) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance {n : ℕ} : HasFiniteProducts (ArcModule n) := hasFiniteProducts_arcModule n

section Abelian

variable {n : ℕ}

open DirectSum

/-- A morphism of `Hⁿ-mod` commutes with the projections onto homogeneous components. -/
lemma hom_decompose {M N : ArcModule n} [Decomposition M.grading] [Decomposition N.grading]
    (f : M ⟶ N) (v : M.carrier) (j : ℤ) :
    f.1 (decompose M.grading v j) = (decompose N.grading (f.1 v) j : N.carrier) := by
  induction v using Decomposition.inductionOn M.grading with
  | zero => simp
  | @homogeneous i m =>
    by_cases h : i = j
    · subst h
      rw [decompose_of_mem_same _ m.2, decompose_of_mem_same _ (f.2.2 i m m.2)]
    · rw [decompose_of_mem_ne _ m.2 h, decompose_of_mem_ne _ (f.2.2 i m m.2) h, map_zero]
  | add v w hv hw =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, hv, hw, map_add,
      decompose_add, DirectSum.add_apply, Submodule.coe_add]

/-- The kernel of `f` in `Hⁿ-mod`: `ker f` with degree-`j` part `M_j ∩ ker f`. -/
def kerModule {M N : ArcModule n} (f : M ⟶ N) : ArcModule n where
  carrier := LinearMap.ker f.1
  grading j := (M.grading j).comap (LinearMap.ker f.1).subtype
  isInternal := by
    classical
    let _ := M.isInternal.chooseDecomposition
    let _ := N.isInternal.chooseDecomposition
    have hM := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun x hx hx' => ?_, ?_⟩
    · have h : (x : M.carrier) ∈ ⨆ (i) (_ : i ≠ j), M.grading i := by
        refine Submodule.iSup_induction _ (motive := fun x : LinearMap.ker f.1 =>
          (x : M.carrier) ∈ ⨆ (i) (_ : i ≠ j), M.grading i) hx' (fun i y hy => ?_)
          (zero_mem _) fun _ _ h₁ h₂ => add_mem h₁ h₂
        refine Submodule.iSup_induction _ (motive := fun x : LinearMap.ker f.1 =>
          (x : M.carrier) ∈ ⨆ (i) (_ : i ≠ j), M.grading i) hy (fun hi y hy => ?_)
          (zero_mem _) fun _ _ h₁ h₂ => add_mem h₁ h₂
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi hy)
      exact Subtype.ext (Submodule.disjoint_def.1 (iSupIndep_def.1 hM.1 j) _ hx h)
    · refine eq_top_iff.2 fun x _ => ?_
      have hker : ∀ j,
          (decompose M.grading (x : M.carrier) j : M.carrier) ∈ LinearMap.ker f.1 :=
        fun j => by
          rw [LinearMap.mem_ker, hom_decompose, LinearMap.mem_ker.1 x.2, decompose_zero,
            DirectSum.zero_apply, Submodule.coe_zero]
      have hx : x = ∑ j ∈ (decompose M.grading (x : M.carrier)).support, ⟨_, hker j⟩ :=
        Subtype.ext (by rw [Submodule.coe_sum]; exact (sum_support_decompose _ _).symm)
      rw [hx]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.mem_iSup_of_mem j (show _ ∈ M.grading j from (decompose M.grading _ j).2)
  act := LinearMap.mk₂ ℤ (fun x v => ⟨M.act x v, by
      rw [LinearMap.mem_ker, f.2.1, LinearMap.mem_ker.1 v.2, map_zero]⟩)
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
  act_mul x y v := Subtype.ext (M.act_mul x y v)
  act_one v := Subtype.ext (M.act_one v)
  act_mem i j x v hx hv := M.act_mem i j x v hx hv
  finite := by have := M.finite; infer_instance

/-- The inclusion `ker f → M`. -/
def kerι {M N : ArcModule n} (f : M ⟶ N) : kerModule f ⟶ M :=
  ⟨(LinearMap.ker f.1).subtype, fun _ _ => rfl, fun _ _ hv => hv⟩

lemma kerι_comp {M N : ArcModule n} (f : M ⟶ N) : kerι f ≫ f = 0 :=
  Subtype.ext (LinearMap.ext fun v => v.2)

/-- `ker f` is a kernel of `f` in `Hⁿ-mod`. -/
def kerIsLimit {M N : ArcModule n} (f : M ⟶ N) : IsLimit (KernelFork.ofι _ (kerι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => ⟨LinearMap.codRestrict _ g.1 fun w => LinearMap.congr_fun (congrArg
      Subtype.val hg) w, fun x w => Subtype.ext (g.2.1 x w), fun j w hw => g.2.2 j w hw⟩)
    (fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl))
    (fun _ _ _ h => Subtype.ext (LinearMap.ext fun w => Subtype.ext
      (LinearMap.congr_fun (congrArg Subtype.val h) w)))

instance : HasKernels (ArcModule n) :=
  ⟨fun f => HasLimit.mk ⟨_, kerIsLimit f⟩⟩

/-- The elements of `N` with zero degree-`j` component. -/
def zeroAt (N : ArcModule n) [Decomposition N.grading] (j : ℤ) : Submodule ℤ N.carrier where
  carrier := {u | (decompose N.grading u j : N.carrier) = 0}
  add_mem' hu hv := by simp_all [decompose_add]
  zero_mem' := by simp
  smul_mem' c u hu := by simp_all [decompose_smul, DirectSum.smul_apply]

/-- The cokernel of `f` in `Hⁿ-mod`: `N / im f` with degree-`j` part the image of `N_j`. -/
def cokerModule {M N : ArcModule n} (f : M ⟶ N) : ArcModule n where
  carrier := N.carrier ⧸ LinearMap.range f.1
  grading j := (N.grading j).map (LinearMap.range f.1).mkQ
  isInternal := by
    let _ := M.isInternal.chooseDecomposition
    let _ := N.isInternal.chooseDecomposition
    refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun x hx hx' => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hx
      have hx'' : (LinearMap.range f.1).mkQ w ∈
          (⨆ (i) (_ : i ≠ j), N.grading i).map (LinearMap.range f.1).mkQ :=
        (iSup₂_le fun i hi => Submodule.map_mono
          (le_iSup₂ (f := fun i (_ : i ≠ j) => N.grading i) i hi) : _ ≤ _) hx'
      obtain ⟨u, hu, hwu⟩ := Submodule.mem_map.1 hx''
      have hle : (⨆ (i) (_ : i ≠ j), N.grading i) ≤ zeroAt N j := iSup₂_le fun i hi y hy =>
        show (decompose N.grading y j : N.carrier) = 0 from decompose_of_mem_ne _ hy hi
      have hu0 : (decompose N.grading u j : N.carrier) = 0 := hle hu
      obtain ⟨v, hv⟩ := (Submodule.Quotient.eq _).1 hwu.symm
      have h : f.1 (decompose M.grading v j) = w := by
        rw [hom_decompose, hv, decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
          decompose_of_mem_same _ hw, hu0, sub_zero]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, h⟩
    · rw [← Submodule.map_iSup, (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
        N.isInternal |>.2, Submodule.map_top, Submodule.range_mkQ]
  act := LinearMap.mk₂ ℤ (fun x q => (LinearMap.range f.1).mapQ (LinearMap.range f.1) (N.act x)
      (fun _ ⟨v, hv⟩ => ⟨M.act x v, by rw [f.2.1, hv]⟩) q)
    (fun _ _ q => by
      induction q using Submodule.Quotient.induction_on
      simp [Submodule.mapQ_apply, ← Submodule.Quotient.mk_add])
    (fun _ _ q => by
      induction q using Submodule.Quotient.induction_on
      simp [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul])
    (fun _ q r => by simp)
    (fun _ _ q => by simp)
  act_mul x y q := by
    induction q using Submodule.Quotient.induction_on
    simp [Submodule.mapQ_apply, N.act_mul]
  act_one q := by
    induction q using Submodule.Quotient.induction_on
    simp [Submodule.mapQ_apply, N.act_one]
  act_mem i j x q hx hq := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hq
    exact Submodule.mem_map_of_mem (N.act_mem i j x w hx hw)
  finite := by have := N.finite; infer_instance

/-- The projection `N → N / im f`. -/
def cokerπ {M N : ArcModule n} (f : M ⟶ N) : N ⟶ cokerModule f :=
  ⟨(LinearMap.range f.1).mkQ, fun _ _ => rfl, fun _ v hv => ⟨v, hv, rfl⟩⟩

lemma comp_cokerπ {M N : ArcModule n} (f : M ⟶ N) : f ≫ cokerπ f = 0 :=
  Subtype.ext (LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)

/-- `N / im f` is a cokernel of `f` in `Hⁿ-mod`. -/
def cokerIsColimit {M N : ArcModule n} (f : M ⟶ N) :
    IsColimit (CokernelCofork.ofπ _ (comp_cokerπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => ⟨(LinearMap.range f.1).liftQ g.1
      (LinearMap.range_le_ker_iff.2 (congrArg Subtype.val hg)),
      fun x q => by
        induction q using Submodule.Quotient.induction_on
        exact g.2.1 x _,
      fun j q hq => by
        obtain ⟨w, hw, rfl⟩ := hq
        exact g.2.2 j w hw⟩)
    (fun _ _ => Subtype.ext (LinearMap.ext fun _ => rfl))
    (fun _ _ _ h => Subtype.ext (Submodule.linearMap_qext _
      ((congrArg Subtype.val h).trans (Submodule.liftQ_mkQ _ _ _).symm)))

instance : HasCokernels (ArcModule n) :=
  ⟨fun f => HasColimit.mk ⟨_, cokerIsColimit f⟩⟩

lemma injective_of_mono {M N : ArcModule n} (f : M ⟶ N) [Mono f] : Function.Injective f.1 := by
  have h : kerι f = 0 := (cancel_mono f).1 (by rw [kerι_comp, zero_comp])
  refine LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot').2 fun v hv => ?_)
  exact congrArg (fun g : kerModule f ⟶ M => g.1 ⟨v, hv⟩) h

lemma surjective_of_epi {M N : ArcModule n} (f : M ⟶ N) [Epi f] : Function.Surjective f.1 := by
  have h : cokerπ f = 0 := (cancel_epi f).1 (by rw [comp_cokerπ, comp_zero])
  intro w
  exact (Submodule.Quotient.mk_eq_zero _).1
    (congrArg (fun g : N ⟶ cokerModule f => g.1 w) h)

/-- A morphism of `Hⁿ-mod` that is bijective is an isomorphism. -/
lemma isIso_of_bijective {M N : ArcModule n} (f : M ⟶ N) (hf : Function.Bijective f.1) :
    IsIso f := by
  let _ := M.isInternal.chooseDecomposition
  let _ := N.isInternal.chooseDecomposition
  let e := LinearEquiv.ofBijective f.1 hf
  have he : ∀ w, f.1 (e.symm w) = w := e.apply_symm_apply
  refine ⟨⟨⟨e.symm.toLinearMap, fun x w => hf.1 ?_, fun j w hw => ?_⟩,
    Subtype.ext (LinearMap.ext fun v => e.symm_apply_apply v),
    Subtype.ext (LinearMap.ext fun w => he w)⟩⟩
  · simp only [LinearEquiv.coe_coe, he, f.2.1]
  · have h : (decompose M.grading (e.symm w) j : M.carrier) = e.symm w :=
      hf.1 (by rw [hom_decompose, he, decompose_of_mem_same _ hw])
    simp only [LinearEquiv.coe_coe]
    rw [← h]
    exact (decompose M.grading _ j).2

lemma mem_range_kernel_ι {M N : ArcModule n} (f : M ⟶ N) (v : M.carrier) (hv : f.1 v = 0) :
    ∃ u, (kernel.ι f).1 u = v :=
  ⟨(kernel.lift f (kerι f) (kerι_comp f)).1 ⟨v, hv⟩,
    congrArg (fun g : kerModule f ⟶ M => g.1 ⟨v, hv⟩) (kernel.lift_ι f _ _)⟩

lemma mem_range_of_cokernel_π {M N : ArcModule n} (f : M ⟶ N) (w : N.carrier)
    (hw : (cokernel.π f).1 w = 0) : ∃ v, f.1 v = w := by
  have h := congrArg (fun g : N ⟶ cokerModule f => g.1 w)
    (cokernel.π_desc f (cokerπ f) (comp_cokerπ f))
  change (cokernel.desc f (cokerπ f) (comp_cokerπ f)).1 ((cokernel.π f).1 w) = _ at h
  rw [hw, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h.symm

/-- In `Hⁿ-mod` every coimage-image comparison is an isomorphism. -/
instance isIso_coimageImageComparison {M N : ArcModule n} (f : M ⟶ N) :
    IsIso (Abelian.coimageImageComparison f) := by
  have hfac := fun v => congrArg (fun g : M ⟶ N => g.1 v) (Abelian.coimage_image_factorisation f)
  change ∀ v, (Abelian.image.ι f).1 ((Abelian.coimageImageComparison f).1
    ((Abelian.coimage.π f).1 v)) = f.1 v at hfac
  refine isIso_of_bijective _ ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun w => ?_⟩
  · obtain ⟨v, rfl⟩ := surjective_of_epi (Abelian.coimage.π f) y
    obtain ⟨u, rfl⟩ := mem_range_kernel_ι f v (by rw [← hfac, hy, map_zero])
    exact congrArg (fun g : kernel f ⟶ Abelian.coimage f => g.1 u)
      (cokernel.condition (kernel.ι f))
  · obtain ⟨v, hv⟩ := mem_range_of_cokernel_π f ((Abelian.image.ι f).1 w)
      (congrArg (fun g : Abelian.image f ⟶ cokernel f => g.1 w)
        (kernel.condition (cokernel.π f)))
    exact ⟨_, injective_of_mono (Abelian.image.ι f) ((hfac v).trans hv)⟩

/-- `Hⁿ-mod` is abelian: all four hypotheses of `Dⁿ` hold. -/
instance : Abelian (ArcModule n) := Abelian.ofCoimageImageComparisonIsIso

end Abelian

/-- A hypothesis of `Dⁿ` holds: `Hⁿ-mod` has kernels (`ker f`, graded by `M_j ∩ ker f`). -/
theorem hasKernels_arcModule (n : ℕ) : HasKernels (ArcModule n) := inferInstance

/-- A hypothesis of `Dⁿ` holds: `Hⁿ-mod` has cokernels (`N / im f`, graded by the image of
`N_j`). -/
theorem hasCokernels_arcModule (n : ℕ) : HasCokernels (ArcModule n) := inferInstance

/-- A hypothesis of `Dⁿ` holds: every coimage-image comparison of `Hⁿ-mod` is an isomorphism. -/
theorem isIso_coimageImageComparison_arcModule (n : ℕ) {M N : ArcModule n} (f : M ⟶ N) :
    IsIso (Abelian.coimageImageComparison f) := inferInstance

/-- The cochain complex with terms `X i` and zero differentials. -/
def zeroDiffComplex {C : Type*} [Category C] [Preadditive C] (X : ℤ → C) :
    CochainComplex C ℤ where
  X := X
  d _ _ := 0

lemma exactAt_zeroDiffComplex_iff {C : Type*} [Category C] [Abelian C] (X : ℤ → C) (i : ℤ) :
    (zeroDiffComplex X).ExactAt i ↔ IsZero (X i) := by
  rw [HomologicalComplex.exactAt_iff]
  exact ⟨fun h => h.isZero_X₂ rfl rfl, fun h => ShortComplex.exact_of_isZero_X₂ _ h⟩

lemma isZero_zeroModule (n : ℕ) : IsZero (zeroModule n) :=
  (IsZero.iff_id_eq_zero _).2 (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))

lemma not_isZero_scalarModule_int : ¬ IsZero (scalarModule ℤ) := fun h =>
  one_ne_zero (congrArg (fun g : scalarModule ℤ ⟶ scalarModule ℤ => g.1 (1 : ℤ))
    (h.eq_of_src (𝟙 _) 0))

/-- `ℤ` in degree `i₀` and `0` elsewhere. -/
def intAt (i₀ : ℤ) : ℤ → ArcModule 0 :=
  fun i => if i = i₀ then scalarModule ℤ else zeroModule 0

/-- `ℤ` in every degree `i ≥ 0` and `0` elsewhere. -/
def intFrom : ℤ → ArcModule 0 := fun i => if 0 ≤ i then scalarModule ℤ else zeroModule 0

/-- Agreement: `ℤ` in degree `0` is a bounded complex of `H⁰-mod` that is not zero in `K⁰`. -/
theorem exists_arcHomotopy_not_isZero :
    ∃ X : ArcHomotopyCategory 0,
      X.obj = (HomotopyCategory.quotient _ _).obj (zeroDiffComplex (intAt 0)) ∧
        ¬ IsZero X.obj := by
  have hz : ∀ i ≠ 0, IsZero (intAt 0 i) := fun i hi => by
    rw [intAt, if_neg hi]; exact isZero_zeroModule 0
  refine ⟨⟨_, 0, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hz i (by omega),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i (by omega)⟩, rfl, fun h => ?_⟩
  have h0 := ((HomotopyCategory.homologyFunctorFactors _ _ 0).app _).isZero_iff.1
    ((HomotopyCategory.homologyFunctor _ _ 0).map_isZero h)
  have h1 := (exactAt_zeroDiffComplex_iff (intAt 0) 0).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 h0)
  rw [intAt, if_pos rfl] at h1
  exact not_isZero_scalarModule_int h1

/-- Non-instance: `ℤ` in every degree, zero differential, is unbounded, so not in `K⁰`. -/
theorem not_exists_arcHomotopy_const :
    ¬ ∃ X : ArcHomotopyCategory 0,
      X.obj = (HomotopyCategory.quotient _ _).obj (zeroDiffComplex fun _ => scalarModule ℤ) := by
  rintro ⟨⟨_, a, b, ha, hb⟩, rfl⟩
  have : (zeroDiffComplex fun _ => scalarModule ℤ).IsStrictlyGE a := ha
  exact not_isZero_scalarModule_int (CochainComplex.isZero_of_isStrictlyGE
    (K := zeroDiffComplex fun _ => scalarModule ℤ) a (a - 1))

/-- `ℤ` in degree `0` is projective in `H⁰-mod` (free of rank one). -/
instance : Projective (scalarModule ℤ) where
  factors {E X} f e _ := by
    let _ := E.isInternal.chooseDecomposition
    let _ := X.isInternal.chooseDecomposition
    obtain ⟨a, ha⟩ := surjective_of_epi e (f.1 1)
    have h1 : (1 : ℤ) ∈ (scalarModule ℤ).grading 0 := by simp [degreeZero]
    let a₀ := (DirectSum.decompose E.grading a 0 : E.carrier)
    have ha₀ : e.1 a₀ = f.1 1 := by
      rw [hom_decompose, ha, DirectSum.decompose_of_mem_same _ (f.2.2 0 1 h1)]
    have hact : ∀ x, E.act x a₀ = Khovanov.arcRingTrace 0 x • a₀ := fun x => by
      conv_lhs => rw [eq_single_trace x, map_smul, ← (ArcAlgebra.Sanity.mul_zero_smul
        (comul ℤ) 1 1).2, map_smul, LinearMap.smul_apply, E.act_one]
    refine ⟨⟨LinearMap.toSpanSingleton ℤ E.carrier a₀, fun x k => ?_, fun j k hk => ?_⟩,
      Subtype.ext (LinearMap.ext_ring ?_)⟩
    · change (Khovanov.arcRingTrace 0 x • k) • a₀ = E.act x (k • a₀)
      rw [map_smul, hact, smul_smul, smul_eq_mul, mul_comm]
    · by_cases hj : j = 0
      · subst hj; exact Submodule.smul_mem _ _ (DirectSum.decompose E.grading a 0).2
      · change k ∈ degreeZero ℤ j at hk
        rw [show degreeZero ℤ j = ⊥ from if_neg hj, Submodule.mem_bot] at hk
        subst hk; simp
    · change e.1 ((1 : ℤ) • a₀) = f.1 1
      rw [one_smul, ha₀]

/-- `ℤ` in degree `0` and `0` elsewhere, as a complex of `HP⁰-mod`. -/
def projIntAt0 : ℤ → ProjArcModule 0 := fun i =>
  if i = 0 then ⟨scalarModule ℤ, inferInstance⟩ else ⟨zeroModule 0, inferInstance⟩

/-- Agreement: `ℤ` in degree `0` (projective in `H⁰-mod`) gives an object of `KP⁰` whose
degree-`0` term is `ℤ`, so `KPⁿ` has objects with nonzero projective terms. -/
theorem exists_projArcHomotopy_int :
    ∃ X : ProjArcHomotopyCategory 0,
      X.obj = (HomotopyCategory.quotient _ _).obj (zeroDiffComplex projIntAt0) ∧
        (X.obj.as.X 0).obj = scalarModule ℤ := by
  have hz : ∀ i ≠ 0, IsZero (projIntAt0 i) := fun i hi => by
    rw [projIntAt0, if_neg hi]
    exact (IsZero.iff_id_eq_zero _).2
      (InducedCategory.hom_ext (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))
  exact ⟨⟨_, 0, 0, (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi => hz i (by omega),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi => hz i (by omega)⟩, rfl,
    show (projIntAt0 0).obj = _ by rw [projIntAt0, if_pos rfl]⟩

/-- Agreement: `ℤ` in degree `0` is a nonzero object of `D⁰`. -/
theorem exists_arcDerived_not_isZero :
    letI := HasDerivedCategory.standard (ArcModule 0)
    ∃ X : ArcDerivedCategory 0, ¬ IsZero X.obj := by
  let _ := HasDerivedCategory.standard (ArcModule 0)
  refine ⟨⟨(DerivedCategory.singleFunctor _ 0).obj (scalarModule ℤ), ⟨0, inferInstance⟩,
    ⟨0, inferInstance⟩⟩, fun h => not_isZero_scalarModule_int ?_⟩
  exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).isZero_iff.1
    ((DerivedCategory.homologyFunctor _ 0).map_isZero h)

/-- Non-instance: `ℤ` in every degree `≥ 0`, zero differential, lies in `D⁺` but has unbounded
cohomology, so it is not isomorphic to any object of `D⁰ = D^b(H⁰-mod)`. -/
theorem not_exists_arcDerived_iso_intFrom :
    letI := HasDerivedCategory.standard (ArcModule 0)
    ¬ ∃ X : ArcDerivedCategory 0,
      Nonempty (X.obj ≅ DerivedCategory.Q.obj (zeroDiffComplex intFrom)) := by
  let _ := HasDerivedCategory.standard (ArcModule 0)
  rintro ⟨X, ⟨e⟩⟩
  obtain ⟨-, b, hb⟩ := X.property
  have h : (DerivedCategory.Q.obj (zeroDiffComplex intFrom)).IsLE b :=
    DerivedCategory.TStructure.t.isLE_of_iso e b
  rw [DerivedCategory.isLE_Q_obj_iff] at h
  have h1 := (exactAt_zeroDiffComplex_iff intFrom (max (b + 1) 0)).1
    ((zeroDiffComplex intFrom).exactAt_of_isLE b (max (b + 1) 0))
  rw [intFrom, if_pos (le_max_right _ _)] at h1
  exact not_isZero_scalarModule_int h1

/-- `op : C ≃ Cᵐᵒᵖ`, linear over `Cᵐᵒᵖ` (right multiplication on `C`). -/
def opEquiv (C : Type*) [Ring C] : C ≃ₗ[Cᵐᵒᵖ] Cᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Agreement: the regular `(C, C)`-bimodule `C` is sweet. -/
theorem isSweetBimodule_self (C : Type*) [Ring C] : IsSweetBimodule C C C where
  finite_left := Module.Finite.self C
  projective_left := inferInstance
  finite_right := Module.Finite.equiv (opEquiv C).symm
  projective_right := Module.Projective.of_equiv' (opEquiv C).symm

/-- Non-instance: the free `(ℤ, ℤ)`-bimodule `ℤ^{(ℕ)}` is projective on both sides but not
finitely generated, hence not sweet. -/
theorem not_isSweetBimodule_finsupp : ¬ IsSweetBimodule ℤ ℤ (ℕ →₀ ℤ) := fun h => by
  have := h.finite_left
  exact (Infinite.not_finite (α := ℕ))
    (Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℤ) (ι := ℕ)))

/-- Degenerate: an `(m, n)`-bimodule with zero left action is zero (`1 ∈ Hᵐ` acts as `id`). -/
theorem subsingleton_of_actLeft_eq_zero {m n : ℕ} (B : ArcBimodule m n) (h : B.actLeft = 0) :
    Subsingleton B.carrier :=
  ⟨fun v w => by rw [← B.actLeft_one v, ← B.actLeft_one w, h]; simp⟩

/-- Degenerate: an `(m, n)`-bimodule with zero right action is zero (`1 ∈ Hⁿ` acts as `id`). -/
theorem subsingleton_of_actRight_eq_zero {m n : ℕ} (B : ArcBimodule m n) (h : B.actRight = 0) :
    Subsingleton B.carrier :=
  ⟨fun v w => by rw [← B.actRight_one v, ← B.actRight_one w, h]; simp⟩

/-- `ℤ` in degree `0` as a `(0, 0)`-bimodule, `H⁰ = ℤ` acting on both sides by multiplication
(through `Tr : H⁰ ≅ ℤ`). -/
def scalarBimodule : ArcBimodule 0 0 where
  carrier := ℤ
  grading := degreeZero ℤ
  isInternal := isInternal_degreeZero ℤ
  actLeft := LinearMap.lsmul ℤ ℤ ∘ₗ Khovanov.arcRingTrace 0
  actRight := (LinearMap.lsmul ℤ ℤ ∘ₗ Khovanov.arcRingTrace 0).flip
  actLeft_mul x y v := by
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, trace_mul, mul_smul]
  actLeft_one v := by
    simp only [LinearMap.comp_apply, LinearMap.lsmul_apply,
      (ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) 1 1).2, trace_single_one, one_smul]
  actRight_mul v x y := by
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply, trace_mul,
      mul_comm (Khovanov.arcRingTrace 0 x), mul_smul]
  actRight_one v := by
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply,
      (ArcAlgebra.Sanity.mul_zero_smul (comul ℤ) 1 1).2, trace_single_one, one_smul]
  act_comm x v y := by
    simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply]
    exact smul_comm _ _ _
  actLeft_mem i j x v hx hv := by
    by_cases hi : i = 0
    · subst hi
      rw [zero_add]
      exact Submodule.smul_mem _ _ hv
    · rw [(arcRingGrading_zero.2 i hi), Submodule.mem_bot] at hx
      simp only [hx, map_zero, LinearMap.zero_apply, zero_mem]
  actRight_mem i j v y hv hy := by
    by_cases hj : j = 0
    · subst hj
      rw [add_zero]
      exact Submodule.smul_mem _ _ hv
    · rw [(arcRingGrading_zero.2 j hj), Submodule.mem_bot] at hy
      simp only [hy, map_zero, zero_mem]

/-- Agreement: `ℤ` in degree `0` is a nonzero `(0, 0)`-bimodule (so the bimodule laws are
satisfied by nonzero objects). -/
theorem nontrivial_scalarBimodule : Nontrivial scalarBimodule.carrier :=
  inferInstanceAs (Nontrivial ℤ)

/-- `Vert₂`: the segments `{k + 1} × [0, 1]`, `k = 0, 1`, as a parametrised flat
`(1, 1)`-tangle. -/
def vert2Emb : FlatTangleEmbedding 1 1 where
  nA := 2
  nL := 0
  arc i s := ((((i : ℕ) : ℝ) + 1, s) : ℝ × ℝ)
  loop j := j.elim0
  smooth_arc _ := contDiff_const.prodMk contDiff_id
  smooth_loop j := j.elim0
  periodic j := j.elim0
  immersion_arc _ _ _ := Or.inr (by simp)
  immersion_loop j := j.elim0
  arc_inj i i' s _ s' _ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ⟨Fin.ext (by exact_mod_cast add_right_cancel h1), h2⟩
  loop_inj j := j.elim0
  arc_ne_loop _ j := j.elim0
  arc_mem _ _ hs := hs
  loop_mem j := j.elim0
  ends x := by
    constructor
    · rintro ⟨k, ⟨hk, rfl⟩ | ⟨hk, rfl⟩⟩
      · exact ⟨⟨k, hk⟩, Or.inl rfl⟩
      · exact ⟨⟨k, hk⟩, Or.inr rfl⟩
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨i, Or.inl ⟨i.2, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨i.2, rfl⟩⟩
  vertical _ := ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩⟩

/-- `Vert₂ ∈ B̂¹₁`. -/
def vert2 : FlatTangle 1 1 := ⟨vert2Emb.image, vert2Emb, rfl⟩

lemma seg_sub (i : Fin 2) {x : ℝ × ℝ} (hx : x ∈ vert2Emb.arc i '' Icc 0 1) :
    vert2Emb.arc i '' Icc 0 1 ⊆ connectedComponentIn vert2.carrier x :=
  (isPreconnected_Icc.image _
    (continuous_const.prodMk continuous_id).continuousOn).subset_connectedComponentIn hx
    (subset_union_of_subset_left (subset_iUnion (fun i => vert2Emb.arc i '' Icc 0 1) i) _)

lemma numCircles_vert2 : vert2.numCircles = 0 := by
  have : IsEmpty ↥(vert2.carrier \ FlatTangle.discardCircles vert2.carrier) := by
    refine ⟨fun ⟨x, hx, hr⟩ => hr ⟨hx, ?_⟩⟩
    rcases hx with hx | hx
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact ⟨vert2Emb.arc i 0, seg_sub i ⟨s, hs, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
        Or.inl rfl⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact j.elim0
  have : IsEmpty
      (ConnectedComponents ↥(vert2.carrier \ FlatTangle.discardCircles vert2.carrier)) :=
    ⟨fun c => (ConnectedComponents.surjective_coe c).elim fun x _ => isEmptyElim x⟩
  exact Nat.card_of_isEmpty

/-- `F(Vert₂) ≅ H¹`: `W(c) Vert₂ b` for `b = c = (01)` is one circle and `Vert₂` has no
closed circles, so `1 ∈ _cF(Vert₂)_b = A{1}` has degree `0`. -/
theorem one_mem_diagramBimodule_grading :
    DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
      DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) 1 ∈
        DiagramBimodule.grading vert2 0 := by
  have : Subsingleton (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1)) := by
    have hv : ∀ k : Fin (2 * 1),
        (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl k) (.inr k) :=
      fun k => .rel _ _ (Or.inr (Or.inr (seg_sub ⟨k, k.2⟩
        (x := FlatTangle.endpoint (.inl k))
        ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)))
    have ht : (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl 0) (.inl 1) :=
      .rel _ _ (Or.inl ⟨0, rfl, Or.inl (by decide)⟩)
    have h : ∀ x, (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl 0) x := by
      rintro (k | k) <;> fin_cases k
      · exact .refl _
      · exact ht
      · exact hv 0
      · exact .trans _ _ _ ht (hv 1)
    exact ⟨fun x y => Quotient.inductionOn₂ x y fun i j =>
      Quotient.sound (.trans _ _ _ (.symm _ _ (h i)) (h j))⟩
  refine Submodule.mem_iSup_of_mem (arc1, arc1) (Submodule.mem_map_of_mem ?_)
  have hc : Fintype.card (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
      Fin vert2.numCircles) = 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, numCircles_vert2,
      Fintype.card_eq_one_iff.2 ⟨Quotient.mk _ (.inl 0), fun _ => Subsingleton.elim _ _⟩]
  have h := one_mem_tensorGrading
    (ι := Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles)
  rw [hc] at h
  simpa using h

instance : Subsingleton (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1)) := by
  have hv : ∀ k : Fin (2 * 1), (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl k) (.inr k) :=
    fun k => .rel _ _ (Or.inr (Or.inr (seg_sub ⟨k, k.2⟩ (x := FlatTangle.endpoint (.inl k))
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)))
  have ht : (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl 0) (.inl 1) :=
    .rel _ _ (Or.inl ⟨0, rfl, Or.inl (by decide)⟩)
  have h : ∀ x, (closureSetoid arc1 arc1 vert2 arc1 arc1).r (.inl 0) x := by
    rintro (k | k) <;> fin_cases k
    · exact .refl _
    · exact ht
    · exact hv 0
    · exact .trans _ _ _ ht (hv 1)
  exact ⟨fun x y => Quotient.inductionOn₂ x y fun i j =>
    Quotient.sound (.trans _ _ _ (.symm _ _ (h i)) (h j))⟩

instance : IsEmpty (Fin vert2.numCircles) := by rw [numCircles_vert2]; infer_instance

instance subsingleton_vert2 : Subsingleton (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
    Fin vert2.numCircles) := by
  constructor
  rintro (a | a) (b | b)
  · exact congrArg _ (Subsingleton.elim a b)
  · exact isEmptyElim b
  · exact isEmptyElim a
  · exact isEmptyElim a

instance : Nonempty (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
    Fin vert2.numCircles) := ⟨.inl (Quotient.mk _ (.inl 0))⟩

instance : Nonempty (Quotient (arc1.circles arc1)) := ⟨Quotient.mk _ 0⟩

lemma card_fiber {α β : Type*} [Subsingleton β] (f : α → β) (K : β) :
    Nat.card {x // f x = K} = Nat.card α :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)

lemma card_fiber_fintype {α β : Type*} [Fintype α] [Subsingleton β] (f : α → β) (K : β)
    [Fintype {x // f x = K}] : Fintype.card {x // f x = K} = Fintype.card α :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)

lemma card_vert2 : Fintype.card (Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕
    Fin vert2.numCircles) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨.inl (Quotient.mk _ (.inl 0)), fun _ => Subsingleton.elim _ _⟩

/-- The left action on `F(Vert₂)`: `x ∈ _c(H¹)_c = A` acts on `y ∈ _cF(Vert₂)_b = A`
(`b = c = (01)`) by the product of `A` (`Id S(c) Id` is a pair of pants, genus `0`): `1_c` acts as
the identity and `X · 1 = X`. -/
theorem actLeft_vert2 (x y : DualNumber ℤ) :
    DiagramBimodule.actLeft vert2
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x))
      (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, y)) =
    DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x * y) := by
  have h : DiagramBimodule.actLeft vert2
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, x))
      (DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, y)) =
      DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1)
        (DiagramBimodule.leftSummand vert2 arc1 arc1 arc1 arc1 (⨂ₜ[ℤ] _, x)
          (⨂ₜ[ℤ] _, y)) := by
    simp [DiagramBimodule.actLeft, ArcAlgebra.single]
  rw [h]
  congr 1
  simp only [DiagramBimodule.leftSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply]
  rw [Fintype.prod_subsingleton _ (.inl (Quotient.mk _ (.inl 0))), if_pos (Subsingleton.elim _ _)]
  simp only [Sum.map_inl, Sum.elim_inl, card_fiber]
  rw [Nat.card_unique (α := Quotient (arc1.circles arc1)), Nat.card_unique (α :=
    Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles)]
  simp only [Nat.card_fin, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.zero_div, pow_zero, map_one, mul_one, mulAlong,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    Fintype.prod_subsingleton _ (Quotient.mk (arc1.circles arc1) 0),
    Fintype.prod_subsingleton _ (Sum.inl (Quotient.mk _ (.inl 0)) :
      Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles),
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext j
  simp only [MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.mulSingle_apply]
  rw [if_pos (subsingleton_vert2.elim _ _), if_pos (subsingleton_vert2.elim _ _)]

/-- The right action on `F(Vert₂)`: `y ∈ _b(H¹)_b = A` acts on `x ∈ _cF(Vert₂)_b = A`
(`b = c = (01)`) by the product of `A`: `1_b` acts as the identity and `1 · X = X`. -/
theorem actRight_vert2 (x y : DualNumber ℤ) :
    DiagramBimodule.actRight vert2 (DirectSum.lof ℤ _
        (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
          DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x))
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, y)) =
    DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x * y) := by
  have h : DiagramBimodule.actRight vert2 (DirectSum.lof ℤ _
        (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
          DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1) (⨂ₜ[ℤ] _, x))
      (ArcAlgebra.single ℤ (DualNumber ℤ) arc1 arc1 (⨂ₜ[ℤ] _, y)) =
      DirectSum.lof ℤ _ (fun p : CrossinglessMatching 1 × CrossinglessMatching 1 =>
        DiagramBimodule.Summand vert2 p.1 p.2) (arc1, arc1)
        (DiagramBimodule.rightSummand vert2 arc1 arc1 arc1 arc1 (⨂ₜ[ℤ] _, x)
          (⨂ₜ[ℤ] _, y)) := by
    simp [DiagramBimodule.actRight, ArcAlgebra.single]
  rw [h]
  congr 1
  simp only [DiagramBimodule.rightSummand, surfaceMul, LinearMap.compr₂_apply,
    LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mulRight_apply]
  rw [Fintype.prod_subsingleton _ (.inl (Quotient.mk _ (.inl 0))), if_pos (Subsingleton.elim _ _)]
  simp only [Sum.map_inl, Sum.elim_inl, card_fiber]
  rw [Nat.card_unique (α := Quotient (arc1.circles arc1)), Nat.card_unique (α :=
    Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles)]
  simp only [Nat.card_fin, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceSub, Nat.zero_div, pow_zero, map_one, mul_one, mulAlong,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply,
    Fintype.prod_subsingleton _ (Quotient.mk (arc1.circles arc1) 0),
    Fintype.prod_subsingleton _ (Sum.inl (Quotient.mk _ (.inl 0)) :
      Quotient (closureSetoid arc1 arc1 vert2 arc1 arc1) ⊕ Fin vert2.numCircles),
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext j
  simp only [MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.mulSingle_apply]
  rw [if_pos (subsingleton_vert2.elim _ _), if_pos (subsingleton_vert2.elim _ _)]

open ArcAlgebra.Sanity (q1)

local notation "a₁" => ArcAlgebra.Sanity.arc1

/-- `(0 1)` is the only crossingless matching of `2` points. -/
instance : Unique (CrossinglessMatching 1) :=
  ⟨⟨a₁⟩, fun m => CrossinglessMatching.ext (funext fun i => by
    have key : ∀ x y : Fin (2 * 1), y ≠ x → y = Fin.rev x := by decide
    exact key i _ (m.pair_ne i))⟩

/-- `H¹ → A`: on each summand `A^{⊗k}` the product of the tensor factors; on the single summand
`_a(H¹)_a = A^{⊗1}` the identification with `A`. -/
def coeff1 : ArcRing 1 →ₗ[ℤ] DualNumber ℤ :=
  DirectSum.toModule ℤ _ _ fun p => PiTensorProduct.lift
    (MultilinearMap.mkPiAlgebra ℤ (Quotient (p.2.circles p.1)) (DualNumber ℤ))

lemma coeff1_single_tprod (w : Quotient (CrossinglessMatching.circles a₁ a₁) → DualNumber ℤ) :
    coeff1 (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (PiTensorProduct.tprod ℤ w)) = w q1 := by
  simp only [coeff1, ArcAlgebra.single, DirectSum.toModule_lof, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_subsingleton _ q1]

lemma coeff1_single (x : DualNumber ℤ) :
    coeff1 (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, x)) = x :=
  coeff1_single_tprod fun _ => x

/-- `A → _a(H¹)_a = A^{⊗1}`, `x ↦ ⊗ x`, linear since the index type is a point. -/
def tp1 : DualNumber ℤ →ₗ[ℤ] ArcAlgebra.Summand ℤ (DualNumber ℤ) a₁ a₁ :=
  (PiTensorProduct.subsingletonEquiv (R := ℤ)
    (s := fun _ : Quotient (CrossinglessMatching.circles a₁ a₁) => DualNumber ℤ)
    q1).symm.toLinearMap

lemma tp1_apply (x : DualNumber ℤ) : tp1 x = ⨂ₜ[ℤ] _, x := by
  show (PiTensorProduct.subsingletonEquiv (R := ℤ)
    (s := fun _ : Quotient (CrossinglessMatching.circles a₁ a₁) => DualNumber ℤ) q1).symm x = _
  exact PiTensorProduct.subsingletonEquiv_symm_apply' q1 x

/-- Every element of `H¹` is `1_a ⊗ coeff1 z`: `H¹ = A`. -/
lemma eq_single_coeff1 (z : ArcRing 1) :
    z = ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, coeff1 z) := by
  have h : LinearMap.id = ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ ∘ₗ (tp1 ∘ₗ coeff1) := by
    refine DirectSum.linearMap_ext ℤ fun p => PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
    obtain rfl : p = (a₁, a₁) := Subsingleton.elim _ _
    change ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (PiTensorProduct.tprod ℤ w) =
      ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁
        (tp1 (coeff1 (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (PiTensorProduct.tprod ℤ w))))
    rw [coeff1_single_tprod, tp1_apply]
    congr 1
    exact congrArg _ (funext fun i => by rw [Subsingleton.elim i q1])
  have hz := LinearMap.congr_fun h z
  rwa [LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, tp1_apply] at hz

/-- `coeff1` is multiplicative: the product of `H¹` is the product of `A` (`mul_arc1`). -/
lemma coeff1_mul (x y : ArcRing 1) :
    coeff1 (ArcAlgebra.mul (comul ℤ) x y) = coeff1 x * coeff1 y := by
  conv_lhs => rw [eq_single_coeff1 x, eq_single_coeff1 y]
  rw [ArcAlgebra.Sanity.mul_arc1, coeff1_single]

lemma coeff1_one : coeff1 (ArcAlgebra.one ℤ (DualNumber ℤ) 1) = 1 := by
  rw [ArcAlgebra.one, finsum_unique]
  change coeff1 (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ 1) = 1
  rw [PiTensorProduct.one_def, coeff1_single_tprod, Pi.one_apply]

/-- `coeff1` respects the gradings: degree `i` of `H¹` is degree `1 - i` of `A` (`deg 1 = 1`). -/
lemma coeff1_mem {i : ℤ} {x : ArcRing 1} (hx : x ∈ arcRingGrading 1 i) :
    coeff1 x ∈ Khovanov.grading ℤ (1 - i) := by
  have h : arcRingGrading 1 i ≤ (Khovanov.grading ℤ (1 - i)).comap coeff1 := by
    unfold arcRingGrading
    refine iSup_le fun p => ?_
    obtain rfl : p = (a₁, a₁) := Subsingleton.elim _ _
    rw [Submodule.map_le_iff_le_comap, tensorGrading, Submodule.span_le]
    rintro t ⟨w, d, hw, hd, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap, coeff1_single_tprod]
    have hd' : d q1 = 1 - i := by
      rw [← Fintype.sum_subsingleton d q1]
      exact_mod_cast hd
    rw [← hd']
    exact hw q1
  exact h hx

/-- Degree `j` of `A` as `H¹`: `Khovanov.grading` (`deg 1 = 1`, `deg X = -1`) shifted by `1`. -/
def gradingA (j : ℤ) : Submodule ℤ (DualNumber ℤ) := Khovanov.grading ℤ (1 - j)

lemma gradingA_zero : gradingA 0 = Khovanov.grading ℤ 1 := by simp [gradingA]

lemma gradingA_two : gradingA 2 = Khovanov.grading ℤ (-1) := by norm_num [gradingA]

lemma mem_grading_one (a : DualNumber ℤ) : a ∈ Khovanov.grading ℤ 1 ↔ a.snd = 0 := by
  rw [Khovanov.grading, if_pos rfl, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    exact ⟨a.fst, TrivSqZeroExt.ext (by simp) (by simp [h])⟩

lemma mem_grading_neg_one (a : DualNumber ℤ) : a ∈ Khovanov.grading ℤ (-1) ↔ a.fst = 0 := by
  rw [Khovanov.grading, if_neg (show (-1 : ℤ) ≠ 1 by decide), if_pos rfl,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h
    exact ⟨a.snd, TrivSqZeroExt.ext (by simp [h]) (by simp)⟩

lemma grading_eq_bot {d : ℤ} (h1 : d ≠ 1) (h2 : d ≠ -1) : Khovanov.grading ℤ d = ⊥ := by
  rw [Khovanov.grading, if_neg h1, if_neg h2]

lemma gradingA_eq_bot {j : ℤ} (h0 : j ≠ 0) (h2 : j ≠ 2) : gradingA j = ⊥ :=
  grading_eq_bot (by omega) (by omega)

lemma eq_smul_one_add_smul_eps (a : DualNumber ℤ) :
    a = a.fst • 1 + a.snd • (DualNumber.eps : DualNumber ℤ) :=
  TrivSqZeroExt.ext (by simp) (by simp)

/-- The product rule of the grading of `A`: `grading d · grading e ⊆ grading (d + e - 1)`. -/
lemma mul_mem_grading {d e f : ℤ} (hf : f = d + e - 1) {a b : DualNumber ℤ}
    (ha : a ∈ Khovanov.grading ℤ d) (hb : b ∈ Khovanov.grading ℤ e) :
    a * b ∈ Khovanov.grading ℤ f := by
  subst hf
  rcases eq_or_ne d 1 with rfl | hd1
  · rw [mem_grading_one] at ha
    rcases eq_or_ne e 1 with rfl | he1
    · rw [show (1 : ℤ) + 1 - 1 = 1 by norm_num, mem_grading_one]
      rw [mem_grading_one] at hb
      simp [ha, hb]
    · rcases eq_or_ne e (-1) with rfl | he2
      · rw [show (1 : ℤ) + -1 - 1 = -1 by norm_num, mem_grading_neg_one]
        rw [mem_grading_neg_one] at hb
        simp [TrivSqZeroExt.fst_mul, hb]
      · rw [grading_eq_bot he1 he2, Submodule.mem_bot] at hb
        subst hb
        simp
  · rcases eq_or_ne d (-1) with rfl | hd2
    · rw [mem_grading_neg_one] at ha
      rcases eq_or_ne e 1 with rfl | he1
      · rw [show (-1 : ℤ) + 1 - 1 = -1 by norm_num, mem_grading_neg_one]
        simp [TrivSqZeroExt.fst_mul, ha]
      · rcases eq_or_ne e (-1) with rfl | he2
        · rw [mem_grading_neg_one] at hb
          have h0 : a * b = 0 := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_mul, ha])
            (by simp [ha, hb])
          rw [h0]
          exact zero_mem _
        · rw [grading_eq_bot he1 he2, Submodule.mem_bot] at hb
          subst hb
          simp
    · rw [grading_eq_bot hd1 hd2, Submodule.mem_bot] at ha
      subst ha
      simp

/-- `A = ℤ·1 ⊕ ℤ·X` is the internal direct sum of its degrees `0` and `2`. -/
lemma isInternal_gradingA : DirectSum.IsInternal gradingA := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun a ha ha' => ?_,
    eq_top_iff.2 fun a _ => ?_⟩
  · rcases eq_or_ne j 0 with rfl | h0
    · have hle : (⨆ (k) (_ : k ≠ (0 : ℤ)), gradingA k) ≤ gradingA 2 :=
        iSup₂_le fun k hk => by
          rcases eq_or_ne k 2 with rfl | hk2
          · exact le_rfl
          · rw [gradingA_eq_bot hk hk2]
            exact bot_le
      rw [gradingA_zero, mem_grading_one] at ha
      have h2 := (mem_grading_neg_one a).1 (by rw [← gradingA_two]; exact hle ha')
      exact TrivSqZeroExt.ext h2 ha
    · rcases eq_or_ne j 2 with rfl | h2
      · have hle : (⨆ (k) (_ : k ≠ (2 : ℤ)), gradingA k) ≤ gradingA 0 :=
          iSup₂_le fun k hk => by
            rcases eq_or_ne k 0 with rfl | hk0
            · exact le_rfl
            · rw [gradingA_eq_bot hk0 hk]
              exact bot_le
        rw [gradingA_two, mem_grading_neg_one] at ha
        have h1 := (mem_grading_one a).1 (by rw [← gradingA_zero]; exact hle ha')
        exact TrivSqZeroExt.ext ha h1
      · rw [gradingA_eq_bot h0 h2, Submodule.mem_bot] at ha
        exact ha
  · rw [eq_smul_one_add_smul_eps a]
    refine add_mem (Submodule.mem_iSup_of_mem 0 ?_) (Submodule.mem_iSup_of_mem 2 ?_)
    · rw [gradingA_zero, mem_grading_one]
      simp
    · rw [gradingA_two, mem_grading_neg_one]
      simp

/-- `A = ℤ[X]/(X²)` as the regular module over `H¹ ≅ A{1}` (`x · v = coeff1 x * v`), graded with
`1` in degree `0` and `X` in degree `2`: Khovanov's `H¹ = P_a` (`a = (01)`), free of rank `1`
over `H¹` and of rank `2` over `ℤ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered. -/
abbrev regularModule1 : ArcModule 1 where
  carrier := DualNumber ℤ
  grading := gradingA
  isInternal := isInternal_gradingA
  act := (LinearMap.mul ℤ (DualNumber ℤ)).comp coeff1
  act_mul x y v := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', coeff1_mul, mul_assoc]
  act_one v := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', coeff1_one, one_mul]
  act_mem i j x v hx hv := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply']
    exact mul_mem_grading (by ring) (coeff1_mem hx) hv
  finite := inferInstanceAs (Module.Finite ℤ (ℤ × ℤ))

lemma regularModule1_act (x : ArcRing 1) (v : DualNumber ℤ) :
    regularModule1.act x v = coeff1 x * v := rfl

lemma one_mem_gradingA : (1 : DualNumber ℤ) ∈ gradingA 0 := by
  rw [gradingA_zero, mem_grading_one]
  simp

lemma eps_mem_gradingA : (DualNumber.eps : DualNumber ℤ) ∈ gradingA 2 := by
  rw [gradingA_two, mem_grading_neg_one]
  simp

/-- `H¹ ≅ A{1}` on the module: `1 ∈ A` has degree `0` and `X` degree `2`. -/
theorem mem_regularModule1_grading :
    (1 : DualNumber ℤ) ∈ regularModule1.grading 0 ∧
      (DualNumber.eps : DualNumber ℤ) ∈ regularModule1.grading 2 :=
  ⟨one_mem_gradingA, eps_mem_gradingA⟩

/-- Agreement: the action is not trivial — `X ∈ H¹` sends `1 ∈ A` to `X ≠ 0`. -/
theorem regularModule1_act_eps_one :
    regularModule1.act (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, DualNumber.eps)) 1 =
      DualNumber.eps ∧ (DualNumber.eps : DualNumber ℤ) ≠ 0 := by
  refine ⟨by rw [regularModule1_act, coeff1_single, mul_one], fun h => ?_⟩
  have := congrArg TrivSqZeroExt.snd h
  simp at this

lemma tprod_mem_tensorGrading {d : ℤ} {v : DualNumber ℤ} (hv : v ∈ Khovanov.grading ℤ d) :
    (⨂ₜ[ℤ] _ : Quotient (CrossinglessMatching.circles a₁ a₁), v) ∈
      tensorGrading ℤ (Quotient (CrossinglessMatching.circles a₁ a₁)) d :=
  Submodule.subset_span ⟨fun _ => v, fun _ => d, fun _ => hv,
    by rw [Fintype.sum_subsingleton _ q1], rfl⟩

/-- `A → H¹`, `v ↦ 1_a ⊗ v`: the inverse of `coeff1`. -/
def ι1 : DualNumber ℤ →ₗ[ℤ] ArcRing 1 := ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ ∘ₗ tp1

lemma ι1_apply (v : DualNumber ℤ) :
    ι1 v = ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, v) := by
  rw [ι1, LinearMap.comp_apply, tp1_apply]

/-- `1_a ⊗ v ∈ H¹` has the degree of `v ∈ A`. -/
lemma ι1_mem {j : ℤ} {v : DualNumber ℤ} (hv : v ∈ gradingA j) : ι1 v ∈ arcRingGrading 1 j := by
  rw [ι1_apply]
  refine Submodule.mem_iSup_of_mem (a₁, a₁) (Submodule.mem_map_of_mem ?_)
  have h := tprod_mem_tensorGrading hv
  exact_mod_cast h

/-- `regularModule1` is projective. This is the source's first claim about `P_a`; here
`P_a = H¹ = A`, and the generator `1 ∈ A` lifts along any epimorphism. -/
instance projective_regularModule1 : Projective regularModule1 where
  factors {E X} f e _ := by
    let _ := E.isInternal.chooseDecomposition
    let _ := X.isInternal.chooseDecomposition
    obtain ⟨a, ha⟩ := surjective_of_epi e (f.1 1)
    let a₀ := (DirectSum.decompose E.grading a 0 : E.carrier)
    have ha₀ : e.1 a₀ = f.1 1 := by
      rw [hom_decompose, ha,
        DirectSum.decompose_of_mem_same _ (f.2.2 0 1 one_mem_gradingA)]
    refine ⟨⟨E.act.flip a₀ ∘ₗ ι1, fun x v => ?_, fun j v hv => ?_⟩,
      Subtype.ext (LinearMap.ext fun v => ?_)⟩
    · change E.act (ι1 (coeff1 x * v)) a₀ = E.act x (E.act (ι1 v) a₀)
      rw [← E.act_mul, ι1_apply, ι1_apply, ← ArcAlgebra.Sanity.mul_arc1 (comul ℤ),
        ← eq_single_coeff1 x]
    · change E.act (ι1 v) a₀ ∈ E.grading j
      have h := E.act_mem j 0 (ι1 v) a₀ (ι1_mem hv) (DirectSum.decompose E.grading a 0).2
      rwa [add_zero] at h
    · change e.1 (E.act (ι1 v) a₀) = f.1 v
      rw [e.2.1, ha₀, ← f.2.1, regularModule1_act, ι1_apply, coeff1_single, mul_one]

/-- `A = ℤ[X]/(X²)` as the regular `(H¹, H¹)`-bimodule, `H¹ ≅ A{1}` acting by multiplication on
both sides, graded with `1` in degree `0` and `X` in degree `2`: Khovanov's `H¹` as a `(1, 1)`-
bimodule (the bimodule `F(Vert₂) ≅ H¹` of the identity tangle), of rank `2` over `ℤ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.a, unnumbered. -/
abbrev regularBimodule1 : ArcBimodule 1 1 where
  carrier := DualNumber ℤ
  grading := gradingA
  isInternal := isInternal_gradingA
  actLeft := (LinearMap.mul ℤ (DualNumber ℤ)).comp coeff1
  actRight := (LinearMap.mul ℤ (DualNumber ℤ)).compl₂ coeff1
  actLeft_mul x y v := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', coeff1_mul, mul_assoc]
  actLeft_one v := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', coeff1_one, one_mul]
  actRight_mul v x y := by
    simp only [LinearMap.compl₂_apply, LinearMap.mul_apply', coeff1_mul, mul_assoc]
  actRight_one v := by
    simp only [LinearMap.compl₂_apply, LinearMap.mul_apply', coeff1_one, mul_one]
  act_comm x v y := by
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mul_apply', mul_assoc]
  actLeft_mem i j x v hx hv := by
    simp only [LinearMap.comp_apply, LinearMap.mul_apply']
    exact mul_mem_grading (by ring) (coeff1_mem hx) hv
  actRight_mem i j v y hv hy := by
    simp only [LinearMap.compl₂_apply, LinearMap.mul_apply']
    exact mul_mem_grading (by ring) hv (coeff1_mem hy)

/-- Agreement: on `A` as a `(1, 1)`-bimodule, `X ∈ H¹` acts by `X` from either side
(`X · 1 = X = 1 · X`), so neither action is trivial. -/
theorem regularBimodule1_act_eps :
    regularBimodule1.actLeft
        (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, DualNumber.eps)) 1 =
      DualNumber.eps ∧
    regularBimodule1.actRight 1
        (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, DualNumber.eps)) =
      DualNumber.eps := by
  constructor
  · change coeff1 (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, DualNumber.eps)) * 1 = _
    rw [coeff1_single, mul_one]
  · change 1 * coeff1 (ArcAlgebra.single ℤ (DualNumber ℤ) a₁ a₁ (⨂ₜ[ℤ] _, DualNumber.eps)) = _
    rw [coeff1_single, one_mul]

/-- Agreement: `A = ℤ[X]/(X²) ≅ H¹` as the regular `(A, A)`-bimodule is sweet — finitely
generated and projective (free of rank `2`) on both sides; the source's `Hⁿ` as an
`(Hⁿ, Hⁿ)`-bimodule at `n = 1`.
See more: Khovanov, A functor-valued invariant of tangles, Definition 1. -/
theorem isSweetBimodule_dualNumber :
    IsSweetBimodule (DualNumber ℤ) (DualNumber ℤ) (DualNumber ℤ) :=
  isSweetBimodule_self _

end Khovanov.ModuleSanity

namespace AliasAgreement.CategoryH
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite Simplicial

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: qt-def-tensor-product-of-chain-complexes. -/
theorem tensorObj_agreement {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (M N : HomologicalComplex C (ComplexShape.up ℤ))
    [M.HasTensor N] (j k i : ℤ) (h : j + k = i) :
    M.ιTensorObj N j k i h ≫ (M.tensorObj N).d i (i + 1) =
      (M.d j (j + 1) ▷ N.X k) ≫ M.ιTensorObj N (j + 1) k (i + 1) (by omega) +
      j.negOnePow • (M.X j ◁ N.d k (k + 1)) ≫ M.ιTensorObj N j (k + 1) (i + 1) (by omega) := by
  first
  | exact Aliases.CategoryH.tensorObj_agreement
      (M := M)
      (N := N)
      (j := j)
      (k := k)
      (i := i)
      (h := h)
  | exact Aliases.CategoryH.tensorObj_agreement
      (M := M)
      (N := N)
      (j := j)
      (k := k)
      (i := i)
      (h := h) ..
  | (apply Aliases.CategoryH.tensorObj_agreement <;> assumption)

end AliasAgreement.CategoryH
