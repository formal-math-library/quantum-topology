import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Flat.Basic

/-!
# Extension of scalars of weight representations

A weight representation over `S` gives one over an `S`-algebra at the image of the parameter,
functorially. When `K` is the field of fractions of a domain `S` the extension is faithful and every
morphism of extensions is, up to a non-zero denominator, the extension of a morphism over `S`.

## Main definitions

* `Canon.WeightRepresentation.baseChange`: the extension of scalars.
* `Canon.WeightRepresentation.mapBaseChange`: the extension of a morphism.

## Main results

* `Canon.WeightRepresentation.mapBaseChange_injective`
* `Canon.WeightRepresentation.exists_smul_eq_mapBaseChange`
-/

noncomputable section

open scoped TensorProduct
open CategoryTheory

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

namespace WeightRepresentation

variable (T : Type u) [CommRing T] [Algebra S T] (V : WeightRepresentation R q)

/-- The image of the parameter. -/
abbrev baseParameter (q : Sˣ) : Tˣ := Units.map (algebraMap S T : S →* T) q

/-- The weight space of the extension. -/
def baseChangeWeightSpace (μ : X) : Submodule T (T ⊗[S] V.space) :=
  LinearMap.range ((V.weightSpace μ).subtype.baseChange T)

theorem tmul_mem_baseChangeWeightSpace {μ : X} (t : T) {v : V.space} (hv : v ∈ V.weightSpace μ) :
    t ⊗ₜ[S] v ∈ V.baseChangeWeightSpace T μ :=
  ⟨t ⊗ₜ ⟨v, hv⟩, rfl⟩

/-- A linear map that sends the elementary tensors of a weight space into a subspace sends the
whole weight space there. -/
theorem mem_of_mem_baseChangeWeightSpace {M : Type*} [AddCommGroup M] [Module T M]
    {N : Submodule T M} (f : T ⊗[S] V.space →ₗ[T] M) {μ : X}
    (h : ∀ v ∈ V.weightSpace μ, f (1 ⊗ₜ[S] v) ∈ N) {x : T ⊗[S] V.space}
    (hx : x ∈ V.baseChangeWeightSpace T μ) : f x ∈ N := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul t v =>
    rw [LinearMap.baseChange_tmul, ← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
    exact Submodule.smul_mem _ _ (h _ v.2)
  | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb

/-- The extension of a weight-space projection. -/
theorem baseChange_weightProj {μ ν : X} {x : T ⊗[S] V.space}
    (hx : x ∈ V.baseChangeWeightSpace T ν) :
    open Classical in (V.weightProj μ).baseChange T x = if ν = μ then x else 0 := by
  classical
  have h := V.mem_of_mem_baseChangeWeightSpace T (N := ⊥)
    ((V.weightProj μ).baseChange T - (if ν = μ then 1 else 0 : Module.End T (T ⊗[S] V.space)))
    (fun v hv => by
      rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.baseChange_tmul]
      rcases eq_or_ne ν μ with rfl | h
      · simp [V.weightProj_self hv]
      · simp [V.weightProj_ne h hv, h]) hx
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
  rw [h]
  split_ifs <;> simp

theorem baseChangeWeightSpace_indep : iSupIndep (V.baseChangeWeightSpace T) := by
  classical
  refine iSupIndep_def.2 fun μ => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have h₀ : (V.weightProj μ).baseChange T x = 0 := (iSup₂_le fun ν hν y hy => by
    rw [LinearMap.mem_ker, V.baseChange_weightProj T hy, if_neg hν] :
      ⨆ (ν) (_ : ν ≠ μ), V.baseChangeWeightSpace T ν ≤
        LinearMap.ker ((V.weightProj μ).baseChange T)) hx'
  rw [V.baseChange_weightProj T hx, if_pos rfl] at h₀
  exact h₀

theorem iSup_baseChangeWeightSpace : ⨆ μ, V.baseChangeWeightSpace T μ = ⊤ := by
  refine eq_top_iff.2 fun x _hx => (Submodule.Quotient.mk_eq_zero _).1 ?_
  clear _hx
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul t v =>
    have h := LinearMap.congr_fun (V.ext_weight
      (f := ((⨆ μ, V.baseChangeWeightSpace T μ).mkQ.restrictScalars S) ∘ₗ
        TensorProduct.mk S T V.space t) (g := 0) fun μ w hw =>
      (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_iSup_of_mem μ (V.tmul_mem_baseChangeWeightSpace T t hw))) v
    exact h
  | add a b ha hb => rw [Submodule.Quotient.mk_add, ha, hb, add_zero]

/-- The quantum Serre expression of extended operators is the extension of theirs. -/
theorem quantumSerre_baseChange {M : Type u} [AddCommGroup M] [Module S M]
    (x : I → Module.End S M) (i j : I) :
    D.quantumSerre (baseParameter T q) (fun l => (x l).baseChange T) i j =
      (D.quantumSerre q x i j).baseChange T := by
  change _ = Module.End.baseChangeHom S T M (D.quantumSerre q x i j)
  simp only [CartanDatum.quantumSerre, map_sum, map_smul, map_mul, map_pow]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← algebraMap_smul T, map_mul, map_pow, map_neg, map_one, map_qBinom, map_pow]
  rfl

/-- A weight representation with its scalars extended. -/
@[reducible]
def baseChange : WeightRepresentation R (baseParameter T q) where
  space := T ⊗[S] V.space
  weightSpace := V.baseChangeWeightSpace T
  weightSpace_indep := V.baseChangeWeightSpace_indep T
  iSup_weightSpace := V.iSup_baseChangeWeightSpace T
  E i := (V.E i).baseChange T
  F i := (V.F i).baseChange T
  E_mem i μ x hx := V.mem_of_mem_baseChangeWeightSpace T _
    (fun v hv => V.tmul_mem_baseChangeWeightSpace T 1 (V.E_mem i μ v hv)) hx
  F_mem i μ x hx := V.mem_of_mem_baseChangeWeightSpace T _
    (fun v hv => V.tmul_mem_baseChangeWeightSpace T 1 (V.F_mem i μ v hv)) hx
  E_F_self i μ x hx := by
    have h := V.mem_of_mem_baseChangeWeightSpace T (N := ⊥)
      ((V.E i).baseChange T * (V.F i).baseChange T - (V.F i).baseChange T * (V.E i).baseChange T -
        qInt (baseParameter T q ^ D.d i) (R.coroot i μ) • (1 : Module.End T (T ⊗[S] V.space)))
      (fun v hv => by
        rw [Submodule.mem_bot]
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
          Module.End.one_apply, LinearMap.baseChange_tmul]
        rw [← TensorProduct.tmul_sub, V.E_F_self i μ v hv, TensorProduct.tmul_smul,
          ← algebraMap_smul T (qInt (q ^ D.d i) (R.coroot i μ)), map_qInt _ (algebraMap S T),
          map_pow,
          sub_self]) hx
    simpa [sub_eq_zero] using h
  E_F_ne i j h := by rw [← LinearMap.baseChange_mul, V.E_F_ne i j h, LinearMap.baseChange_mul]
  serre_E i j h := by
    rw [quantumSerre_baseChange, V.serre_E i j h, LinearMap.baseChange_zero]
  serre_F i j h := by
    rw [quantumSerre_baseChange, V.serre_F i j h, LinearMap.baseChange_zero]

/-- The extension of a morphism. -/
def mapBaseChange {V W : WeightRepresentation R q} (f : V ⟶ W) :
    V.baseChange T ⟶ W.baseChange T where
  toLinearMap := f.toLinearMap.baseChange T
  map_mem μ x hx := V.mem_of_mem_baseChangeWeightSpace T _
    (fun v hv => W.tmul_mem_baseChangeWeightSpace T 1 (f.map_mem μ v hv)) hx
  comm_E i x := by
    refine LinearMap.congr_fun (?_ : f.toLinearMap.baseChange T ∘ₗ (V.E i).baseChange T =
      (W.E i).baseChange T ∘ₗ f.toLinearMap.baseChange T) x
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange T) (LinearMap.ext (f.comm_E i))
  comm_F i x := by
    refine LinearMap.congr_fun (?_ : f.toLinearMap.baseChange T ∘ₗ (V.F i).baseChange T =
      (W.F i).baseChange T ∘ₗ f.toLinearMap.baseChange T) x
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    exact congrArg (LinearMap.baseChange T) (LinearMap.ext (f.comm_F i))

@[simp]
theorem mapBaseChange_toLinearMap {V W : WeightRepresentation R q} (f : V ⟶ W) :
    (mapBaseChange T f).toLinearMap = f.toLinearMap.baseChange T := rfl

theorem mapBaseChange_id (V : WeightRepresentation R q) : mapBaseChange T (𝟙 V) = 𝟙 _ :=
  hom_ext (LinearMap.baseChange_id)

theorem mapBaseChange_comp {U V W : WeightRepresentation R q} (f : U ⟶ V) (g : V ⟶ W) :
    mapBaseChange T (f ≫ g) = mapBaseChange T f ≫ mapBaseChange T g :=
  hom_ext (LinearMap.baseChange_comp ..)

theorem mapBaseChange_add {V W : WeightRepresentation R q} (f g : V ⟶ W) :
    mapBaseChange T (f + g) = mapBaseChange T f + mapBaseChange T g :=
  hom_ext (LinearMap.baseChange_add f.toLinearMap g.toLinearMap)

theorem mapBaseChange_smul {V W : WeightRepresentation R q} (c : S) (f : V ⟶ W) :
    mapBaseChange T (c • f) = algebraMap S T c • mapBaseChange T f :=
  hom_ext (by simp [LinearMap.baseChange_smul])

section Fraction

variable [IsDomain S] {K : Type u} [Field K] [Algebra S K] [IsFractionRing S K]
variable {V W : WeightRepresentation R q}

omit [IsDomain S] in
theorem tmul_one_injective :
    Function.Injective (fun v : V.space => (1 : K) ⊗ₜ[S] v) := by
  intro x y h
  let b := Module.Free.chooseBasis S V.space
  have h' := congrArg (Algebra.TensorProduct.basis K b).repr h
  simp only [Algebra.TensorProduct.basis_repr_tmul, one_smul] at h'
  exact b.repr.injective
    (Finsupp.mapRange_injective _ (map_zero _) (IsFractionRing.injective S K) h')

omit [IsDomain S] in
/-- Extension to the field of fractions is faithful. -/
theorem mapBaseChange_injective :
    Function.Injective (mapBaseChange K : (V ⟶ W) → (V.baseChange K ⟶ W.baseChange K)) :=
  fun f g h => hom_ext (LinearMap.ext fun v => tmul_one_injective (K := K)
    (LinearMap.congr_fun (congrArg Hom.toLinearMap h) (1 ⊗ₜ v)))

/-- A morphism of extensions is, up to a denominator, the extension of a morphism. -/
theorem exists_smul_eq_mapBaseChange (f : V.baseChange K ⟶ W.baseChange K) :
    ∃ c : S, c ≠ 0 ∧ ∃ g : V ⟶ W, algebraMap S K c • f = mapBaseChange K g := by
  classical
  let b := Module.Free.chooseBasis S V.space
  let b' := Module.Free.chooseBasis S W.space
  obtain ⟨⟨c, hc⟩, hg⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S) Finset.univ
    fun p : Module.Free.ChooseBasisIndex S V.space × Module.Free.ChooseBasisIndex S W.space =>
      (Algebra.TensorProduct.basis K b').repr (f.toLinearMap (1 ⊗ₜ b p.1)) p.2
  choose a ha using fun p => hg p (Finset.mem_univ p)
  let g : V.space →ₗ[S] W.space := b.constr S fun i => ∑ j, a (i, j) • b' j
  have hgf : ∀ v, algebraMap S K c • f.toLinearMap (1 ⊗ₜ v) = 1 ⊗ₜ g v := fun v => by
    refine LinearMap.congr_fun (b.ext (f₁ := (algebraMap S K c • f.toLinearMap).restrictScalars S ∘ₗ
      TensorProduct.mk S K V.space 1) (f₂ := TensorProduct.mk S K W.space 1 ∘ₗ g) fun i => ?_) v
    apply (Algebra.TensorProduct.basis K b').repr.injective
    refine Finsupp.ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.smul_apply,
      TensorProduct.mk_apply, g, b.constr_basis]
    rw [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, b'.repr_sum_self,
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simpa [Algebra.smul_def] using (ha (i, j)).symm
  have inj := tmul_one_injective (K := K) (V := W)
  refine ⟨c, nonZeroDivisors.ne_zero hc, ⟨g, fun μ v hv => ?_, fun i v => inj ?_,
    fun i v => inj ?_⟩,
    hom_ext (LinearMap.ext fun x => ?_)⟩
  · have e : W.weightProj μ (g v) = g v := inj (by
      change (1 : K) ⊗ₜ[S] W.weightProj μ (g v) = 1 ⊗ₜ g v
      rw [← LinearMap.baseChange_tmul (W.weightProj μ) 1 (g v), ← hgf, map_smul,
        W.baseChange_weightProj K (f.map_mem μ _ (V.tmul_mem_baseChangeWeightSpace K 1 hv)),
        if_pos rfl])
    rw [← e]
    exact W.weightProj_mem μ _
  · change (1 : K) ⊗ₜ[S] g (V.E i v) = 1 ⊗ₜ W.E i (g v)
    rw [← hgf, ← LinearMap.baseChange_tmul (W.E i) 1 (g v), ← hgf, map_smul,
      ← LinearMap.baseChange_tmul (V.E i) 1 v]
    exact congrArg _ (f.comm_E i _)
  · change (1 : K) ⊗ₜ[S] g (V.F i v) = 1 ⊗ₜ W.F i (g v)
    rw [← hgf, ← LinearMap.baseChange_tmul (W.F i) 1 (g v), ← hgf, map_smul,
      ← LinearMap.baseChange_tmul (V.F i) 1 v]
    exact congrArg _ (f.comm_F i _)
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul t v =>
      rw [← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
      exact congrArg _ (hgf v)
    | add a b ha hb => rw [map_add, map_add, ha, hb]

end Fraction

end WeightRepresentation

end Canon
