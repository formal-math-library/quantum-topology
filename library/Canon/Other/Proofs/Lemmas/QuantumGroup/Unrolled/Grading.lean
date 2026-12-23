import Canon.Other.Proofs.Category.ObjectGrading
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.BracketSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Line
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.QuantumGroup.Unrolled.Periodicity

/-!
# The grading and the periodicity action on the weight modules

The weight modules are graded by the classes of their weights modulo `2ℤ`. The one-dimensional
modules of weights in `r ℤ` braid with each degree by a scalar, move the weights of every module
and so act freely, and carry `V_α` to `V_(α + m r)`; in a degree outside the integers the modules
`V_(a + 2 i)` with `i < r'` meet each orbit exactly once.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct

namespace Canon

namespace UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {X Y : UnrolledWeightModule r}
  {g h : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-! ### The grading -/

lemma weightDegree_of_iSup
    (hspan : ⨆ (μ : ℂ) (_ : QuotientAddGroup.mk μ = g), weightSpace X.obj μ = ⊤) :
    weightDegree g X := fun ν hν => by
  by_contra hne
  refine hν ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  have hle : ⨆ (μ : ℂ) (_ : QuotientAddGroup.mk μ = g), weightSpace X.obj μ ≤
      ⨆ (μ : ℂ) (_ : μ ≠ ν), weightSpace X.obj μ :=
    iSup₂_le fun μ hμ => le_iSup₂_of_le μ (fun e => hne (e ▸ hμ)) le_rfl
  exact Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (X.obj.action H) ν) x hx
    (hle (hspan ▸ Submodule.mem_top))

lemma weightDegree_tensor (hX : weightDegree g X) (hY : weightDegree h Y) :
    weightDegree (g + h) (X ⊗ Y) := by
  refine weightDegree_of_iSup (eq_top_iff.2 ?_)
  suffices H : ∀ (x : X.obj) (y : Y.obj), (x ⊗ₜ[ℂ] y : (X ⊗ Y).obj) ∈
      ⨆ (μ : ℂ) (_ : QuotientAddGroup.mk μ = g + h), weightSpace (X ⊗ Y).obj μ by
    intro t _
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul x y => exact H x y
    | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
  intro x y
  induction (X.property.1 ▸ Submodule.mem_top : x ∈ ⨆ μ, weightSpace X.obj μ) using
      Submodule.iSup_induction' with
  | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
  | add a b _ _ ha hb => rw [TensorProduct.add_tmul]; exact add_mem ha hb
  | mem μ x hx =>
    induction (Y.property.1 ▸ Submodule.mem_top : y ∈ ⨆ ν, weightSpace Y.obj ν) using
        Submodule.iSup_induction' with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
    | mem ν y hy =>
      by_cases hx0 : x = 0
      · rw [hx0, TensorProduct.zero_tmul]; exact zero_mem _
      by_cases hy0 : y = 0
      · rw [hy0, TensorProduct.tmul_zero]; exact zero_mem _
      refine Submodule.mem_iSup_of_mem (μ + ν) (Submodule.mem_iSup_of_mem ?_
        (tmul_mem_weightSpace hx hy))
      rw [QuotientAddGroup.mk_add, hX μ ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩),
        hY ν ((Submodule.ne_bot_iff _).2 ⟨y, hy, hy0⟩)]

lemma weightDegree_rightDual (hX : weightDegree g X) : weightDegree (-g) Xᘁ := fun ρ hρ => by
  obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff _).1 hρ
  set ψ : Module.Dual ℂ X.obj := φ with hψ
  obtain ⟨ν, x, hx, hψx⟩ : ∃ ν, ∃ x ∈ weightSpace X.obj ν, ψ x ≠ 0 := by
    by_contra! H
    exact hφ0 (linearMap_ext_of_iSup X.property.1 (f := ψ) (g := 0) fun ν x hx => H ν x hx)
  have e : ψ (X.obj.action (HopfAlgebra.antipode ℂ H) x) = ρ * ψ x :=
    LinearMap.congr_fun (mem_weightSpace.1 hφ) x
  rw [antipode_H, map_neg, LinearMap.neg_apply, map_neg, mem_weightSpace.1 hx, map_smul,
    smul_eq_mul, ← neg_mul] at e
  rw [← mul_right_cancel₀ hψx e, QuotientAddGroup.mk_neg,
    hX ν ((Submodule.ne_bot_iff _).2 ⟨x, hx, fun h => hψx (by rw [h, map_zero])⟩)]

lemma linearMap_mem_weightSpace (f : X ⟶ Y) {μ : ℂ} {x : X.obj}
    (hx : x ∈ weightSpace X.obj μ) : linearMap f x ∈ weightSpace Y.obj μ :=
  mem_weightSpace.2 (by rw [← linearMap_comm, mem_weightSpace.1 hx, map_smul])

/-- The classes of weights modulo `2ℤ` grade the weight modules. -/
theorem isObjectGrading_weightDegree : IsObjectGrading (weightDegree (r := r)) where
  tensor := weightDegree_tensor
  rightDual := weightDegree_rightDual
  hom_eq_zero {g h V W} hne hV hW f := by
    refine hom_ext_linearMap (linearMap_ext_of_iSup V.property.1 fun μ x hx => ?_)
    show linearMap f x = 0
    by_contra h0
    exact hne ((hV μ ((Submodule.ne_bot_iff _).2 ⟨x, hx,
        fun e => h0 (by rw [e, map_zero])⟩)).symm.trans
      (hW μ ((Submodule.ne_bot_iff _).2 ⟨_, linearMap_mem_weightSpace f hx, h0⟩)))

/-- The projection to the sum of the weight spaces of the class `c`. -/
def classProjection (X : UnrolledWeightModule r) (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    Module.End ℂ X.obj :=
  letI := Classical.decEq (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  eigenMap (X.obj.action H) fun μ => if QuotientAddGroup.mk μ = c then 1 else 0

lemma classProjection_apply {μ : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj μ) (c) [Decidable
    ((QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = c)] :
    classProjection X c x = if QuotientAddGroup.mk μ = c then x else 0 := by
  rw [classProjection, eigenMap_apply (mem_weightSpace.1 hx)]
  split_ifs <;> simp

lemma classProjection_comm (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (u : UnrolledQuantumGroup.Carrier r) :
    classProjection X c * X.obj.action u = X.obj.action u * classProjection X c := by
  classical
  have hu : u ∈ Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)) :=
    adjoin_generators (r := r) ▸ Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | algebraMap a => rw [AlgHom.commutes]; exact (Algebra.commutes _ _).symm
  | add a b _ _ ha hb => rw [map_add, mul_add, add_mul, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | mem s hs =>
    refine linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_
    obtain ⟨ν, hν, hsx⟩ : ∃ ν : ℂ, (QuotientAddGroup.mk ν : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) =
        QuotientAddGroup.mk μ ∧ X.obj.action s x ∈ weightSpace X.obj ν := by
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · refine ⟨μ + 2 * ((1 : ℕ) : ℂ), (QuotientAddGroup.eq).2 ?_,
          by simpa using E_pow_mem_weightSpace hx 1⟩
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by simp⟩
      · refine ⟨μ - 2 * ((1 : ℕ) : ℂ), (QuotientAddGroup.eq).2 ?_,
          by simpa using F_pow_mem_weightSpace hx 1⟩
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by simp⟩
      · exact ⟨μ, rfl, by rw [mem_weightSpace.1 hx]; exact Submodule.smul_mem _ _ hx⟩
      · exact ⟨μ, rfl, by rw [X.property.2 μ x hx]; exact Submodule.smul_mem _ _ hx⟩
      · exact ⟨μ, rfl, by rw [X.property.action_Kinv hx]; exact Submodule.smul_mem _ _ hx⟩
    rw [Module.End.mul_apply, Module.End.mul_apply, classProjection_apply hsx,
      classProjection_apply hx, hν]
    split_ifs <;> simp

/-- Every weight module is a sum of homogeneous ones. -/
theorem isSumOfHomogeneous (X : UnrolledWeightModule r) :
    ∃ (n : ℕ) (f : Fin n → UnrolledWeightModule r)
      (g : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), (∀ i, weightDegree (g i) (f i)) ∧
        ∃ b : Bicone f, Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  classical
  set S := (Module.End.finite_hasEigenvalue (X.obj.action H)).toFinset.image
    fun μ => (QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  set c : Fin S.card → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun i => (S.equivFin.symm i).1
  have hc : Function.Injective c := Subtype.val_injective.comp S.equivFin.symm.injective
  have hP : ∀ i u, ∀ x ∈ LinearMap.range (classProjection X (c i)),
      X.obj.action u x ∈ LinearMap.range (classProjection X (c i)) := fun i u x ⟨y, hy⟩ =>
    ⟨X.obj.action u y, by rw [← hy]; exact LinearMap.congr_fun (classProjection_comm _ u) y⟩
  let f : Fin S.card → UnrolledWeightModule r := fun i =>
    ⟨subModule _ (hP i), isWeightModule_subModule _ _ X.property⟩
  have hfix : ∀ i, ∀ x ∈ LinearMap.range (classProjection X (c i)),
      classProjection X (c i) x = x := by
    rintro i _ ⟨y, rfl⟩
    refine LinearMap.congr_fun (linearMap_ext_of_iSup X.property.1
      (f := classProjection X (c i) ∘ₗ classProjection X (c i)) (g := classProjection X (c i))
      fun μ x hx => ?_) y
    simp only [LinearMap.comp_apply, classProjection_apply hx]
    split_ifs with h
    · rw [classProjection_apply hx, if_pos h]
    · rw [map_zero]
  have hdeg : ∀ i, weightDegree (c i) (f i) := fun i μ hμ => by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
    by_contra hne
    have hx' : (x : LinearMap.range (classProjection X (c i))).1 ∈ weightSpace X.obj μ :=
      mem_weightSpace.2 (congrArg Subtype.val (mem_weightSpace.1 hx))
    have := (classProjection_apply hx' (c i)).symm.trans (hfix i _ x.2)
    rw [if_neg hne] at this
    exact hx0 (Subtype.ext this.symm)
  let ι : ∀ i, f i ⟶ X := fun i => ObjectProperty.homMk
    ⟨FGModuleCat.ofHom (LinearMap.range (classProjection X (c i))).subtype, fun _ => rfl⟩
  let π : ∀ i, X ⟶ f i := fun i => ObjectProperty.homMk
    ⟨FGModuleCat.ofHom (classProjection X (c i)).rangeRestrict, fun u => LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (classProjection_comm (c i) u) x)⟩
  refine ⟨S.card, f, c, hdeg, { pt := X, π := π, ι := ι, ι_π := fun i j => ?_ },
    ⟨isBilimitOfTotal _ (hom_ext_linearMap ?_)⟩, ⟨Iso.refl _⟩⟩
  · split_ifs with h
    · subst h
      exact hom_ext_linearMap (LinearMap.ext fun y => Subtype.ext (hfix i _ y.2))
    · refine hom_ext_linearMap (LinearMap.ext fun y => Subtype.ext ?_)
      show classProjection X (c j) (y : LinearMap.range (classProjection X (c i))).1 = 0
      rw [← hfix i _ y.2]
      refine LinearMap.congr_fun (linearMap_ext_of_iSup X.property.1
        (f := classProjection X (c j) ∘ₗ classProjection X (c i)) (g := 0) fun μ x hx => ?_) _
      simp only [LinearMap.comp_apply, classProjection_apply hx, LinearMap.zero_apply]
      split_ifs with h1
      · rw [classProjection_apply hx, if_neg fun h2 => h (hc (h1.symm.trans h2))]
      · rw [map_zero]
  · show linearMap (∑ i, π i ≫ ι i) = _
    rw [show linearMap (∑ i, π i ≫ ι i) = ∑ i, linearMap (π i ≫ ι i) from
      map_sum (AddMonoidHom.mk' (fun f : X ⟶ X => linearMap f) fun _ _ => rfl) _ _]
    refine linearMap_ext_of_iSup X.property.1 fun μ x hx => ?_
    rw [LinearMap.sum_apply]
    show ∑ i, classProjection X (c i) x = x
    by_cases hx0 : x = 0
    · simp [hx0]
    have hμ : (QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ∈ S :=
      Finset.mem_image.2 ⟨μ, (Set.Finite.mem_toFinset _).2
        (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.2 (mem_weightSpace.1 hx), hx0⟩), rfl⟩
    rw [Finset.sum_eq_single (S.equivFin ⟨_, hμ⟩)]
    · rw [classProjection_apply hx, if_pos (by simp [c])]
    · intro i _ hi
      rw [classProjection_apply hx, if_neg fun e => hi ?_]
      exact (S.equivFin.eq_symm_apply.1 (Subtype.ext e)).symm
    · simp

/-! ### The one-dimensional modules -/

lemma hasScalarEnd_lineModule (m : ℤ) : HasScalarEnd_o ℂ (lineModule r m) := by
  refine ⟨⟨fun a b hab => ?_, fun f => ⟨(linearMap f (1 : ℂ) : ℂ), ?_⟩⟩⟩
  · have h : a * (1 : ℂ) = b * (1 : ℂ) := congrArg (fun f => (linearMap f (1 : ℂ) : ℂ)) hab
    simpa using h
  · exact hom_ext_linearMap (LinearMap.ext_ring (@mul_one ℂ _ (linearMap f (1 : ℂ))))

theorem hasScalarEnd_tensorUnit : HasScalarEnd_o ℂ (𝟙_ (UnrolledWeightModule r)) :=
  haveI := hasScalarEnd_lineModule (r := r) 0
  hasScalarEnd_of_iso lineModuleZeroIso.symm

lemma isInvertibleObject_lineModule (m : ℤ) : IsInvertibleObject (lineModule r m) :=
  ⟨lineModule r (-m),
    ⟨lineModuleTensorIso m (-m) ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ lineModuleZeroIso⟩,
    ⟨lineModuleTensorIso (-m) m ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ lineModuleZeroIso⟩⟩

lemma weightSpace_add_ne_bot {m : ℤ} (e : lineModule r m ⊗ X ≅ X) {μ : ℂ}
    (hμ : weightSpace X.obj μ ≠ ⊥) : weightSpace X.obj ((m : ℂ) * r + μ) ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  set t : (lineModule r m ⊗ X).obj := ((1 : ℂ) ⊗ₜ[ℂ] x : ℂ ⊗[ℂ] X.obj)
  refine (Submodule.ne_bot_iff _).2 ⟨linearMap e.hom t,
    linearMap_mem_weightSpace _ (tmul_mem_weightSpace (mem_weightSpace_lineModule m (1 : ℂ)) hx),
    fun h0 => hx0 ?_⟩
  have h1 : t = 0 := by
    have := congrArg (fun g => linearMap g t) e.hom_inv_id
    simp only [linearMap_comp, LinearMap.comp_apply] at this
    rw [h0, map_zero] at this
    exact this.symm
  have h2 : ((1 : ℂ) ⊗ₜ[ℂ] x : ℂ ⊗[ℂ] X.obj) = 0 := h1
  have h3 := congrArg (TensorProduct.lid ℂ X.obj) h2
  rwa [TensorProduct.lid_tmul, one_smul, map_zero] at h3

/-- A non-zero periodicity object moves every module with scalar endomorphisms. -/
theorem isEmpty_periodicity_tensor_iso (V : UnrolledWeightModule r) (hV : HasScalarEnd_o ℂ V)
    {k : ℤ} (hk : k ≠ 0) : IsEmpty ((periodicity r).obj ⟨k⟩ ⊗ V ≅ V) := by
  refine ⟨fun e => ?_⟩
  set m : ℤ := if Even r then k else 2 * k with hm
  have hm0 : m ≠ 0 := by rw [hm]; split_ifs <;> omega
  obtain ⟨μ, hμ⟩ : ∃ μ, weightSpace V.obj μ ≠ ⊥ := by
    by_contra! H
    have h0 : (𝟙 V) = 0 := hom_ext_linearMap (linearMap_ext_of_iSup V.property.1 fun μ x hx => by
      obtain rfl := (Submodule.mem_bot ℂ).1 (H μ ▸ hx)
      exact (map_zero _).trans (map_zero _).symm)
    exact one_ne_zero (hV.bijective_smul_id.1
      (show (1 : ℂ) • 𝟙 V = (0 : ℂ) • 𝟙 V by rw [h0, smul_zero, smul_zero]))
  have hall : ∀ j : ℕ, weightSpace V.obj (μ + j * ((m : ℂ) * r)) ≠ ⊥ := by
    intro j
    induction j with
    | zero => simpa using hμ
    | succ j ih =>
      rw [show μ + ((j + 1 : ℕ) : ℂ) * ((m : ℂ) * r) = (m : ℂ) * r + (μ + j * ((m : ℂ) * r)) by
        push_cast; ring]
      exact weightSpace_add_ne_bot (X := V) (m := m) e ih
  have hinj : Function.Injective fun j : ℕ => μ + (j : ℂ) * ((m : ℂ) * r) := fun a b hab => by
    have h1 : (a : ℂ) * ((m : ℂ) * r) = b * ((m : ℂ) * r) := add_left_cancel hab
    exact Nat.cast_injective (mul_right_cancel₀
      (mul_ne_zero (Int.cast_ne_zero.2 hm0) (Nat.cast_ne_zero.2 (NeZero.ne r))) h1)
  exact (Set.infinite_range_of_injective hinj)
    ((Module.End.finite_hasEigenvalue (V.obj.action H)).subset
      (by rintro _ ⟨j, rfl⟩; exact hall j))

lemma qPow_mul_intCast_eq {μ ν : ℂ} (m : ℤ)
    (h : (QuotientAddGroup.mk μ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = QuotientAddGroup.mk ν) :
    qPow r (μ * (m * r)) = qPow r (ν * (m * r)) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  rw [show ν * ((m : ℂ) * r) = μ * (m * r) + 2 * r * ((n * m : ℤ) : ℂ) by
    simp only [zsmul_eq_mul] at hn; push_cast; linear_combination -((m : ℂ) * r) * hn,
    qPow_add_two_mul]

lemma lineModule_action_F (m : ℤ) (x : (lineModule r m).obj) :
    (lineModule r m).obj.action F x = 0 := by
  rw [lineModule_action, lineCharacter, lift_F, zero_smul]

/-- The double braiding of a module of degree `g` with a one-dimensional module is a scalar. -/
lemma monodromy_lineModule (hX : weightDegree g X) (m : ℤ) :
    (β_ X (lineModule r m)).hom ≫ (β_ (lineModule r m) X).hom =
      qPow r (g.out * (m * r)) • 𝟙 (X ⊗ lineModule r m) := by
  refine hom_ext_linearMap (TensorProduct.ext (linearMap_ext_of_iSup X.property.1
    fun μ x hx => LinearMap.ext fun y => ?_))
  by_cases hx0 : x = 0
  · simp [hx0]
  show rMatrixBraiding (lineModule r m).obj X.obj (rMatrixBraiding X.obj (lineModule r m).obj
    (x ⊗ₜ[ℂ] y)) = qPow r (g.out * (m * r)) • (x ⊗ₜ[ℂ] y)
  have h1 : rMatrixBraiding X.obj (lineModule r m).obj (x ⊗ₜ[ℂ] y) =
      qPow r (μ * (m * r) / 2) • ((y : (lineModule r m).obj) ⊗ₜ[ℂ] x) := by
    rw [rMatrixBraiding_tmul hx (mem_weightSpace_lineModule m y), Finset.sum_eq_single 0]
    · simp [rMatrixCoeff]
    · intro n _ hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ, map_mul, Module.End.mul_apply, lineModule_action_F, map_zero,
        TensorProduct.zero_tmul, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos r)) h
  have h2 : rMatrixBraiding (lineModule r m).obj X.obj (y ⊗ₜ[ℂ] x) =
      qPow r (m * r * μ / 2) • (x ⊗ₜ[ℂ] (y : (lineModule r m).obj)) := by
    rw [rMatrixBraiding_tmul (mem_weightSpace_lineModule m y) hx, Finset.sum_eq_single 0]
    · simp [rMatrixCoeff]
    · intro n _ hn
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ (E : UnrolledQuantumGroup.Carrier r), map_mul (lineModule r m).obj.action,
        Module.End.mul_apply, lineModule_action_E, map_zero, TensorProduct.tmul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos r)) h
  rw [h1, map_smul, h2, smul_smul, ← qPow_add]
  congr 1
  rw [← qPow_mul_intCast_eq m ((hX μ ((Submodule.ne_bot_iff _).2 ⟨x, hx, hx0⟩)).trans
    g.out_eq'.symm)]
  ring_nf

/-- The periodicity objects braid with each degree by a bicharacter. -/
theorem exists_pairing_periodicity :
    ∃ ψ : (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → ℤ → ℂˣ,
      (∀ g h z, ψ (g + h) z = ψ g z * ψ h z) ∧ (∀ g z y, ψ g (z + y) = ψ g z * ψ g y) ∧
      ∀ g z, ∀ V : UnrolledWeightModule r, weightDegree g V →
        (β_ V ((periodicity r).obj ⟨z⟩)).hom ≫ (β_ ((periodicity r).obj ⟨z⟩) V).hom =
          (ψ g z : ℂ) • 𝟙 (V ⊗ (periodicity r).obj ⟨z⟩) := by
  refine ⟨fun g z => Units.mk0 (qPow r (g.out * (((if Even r then z else 2 * z : ℤ) : ℂ) * r)))
    (qPow_ne_zero _ _), fun g h z => ?_, fun g z y => ?_, fun g z V hV =>
    monodromy_lineModule hV _⟩
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, ← qPow_add, ← add_mul]
    exact qPow_mul_intCast_eq _ (by simp)
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, ← qPow_add]
    split_ifs <;> push_cast <;> ring_nf

/-- The image of the integers is symmetric. -/
theorem neg_mem_integerDegrees {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∈ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    -g ∈ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  obtain ⟨n, rfl⟩ := hg
  exact ⟨-n, by simp⟩

/-- Finitely many translates of the image of the integers do not cover `ℂ / 2ℤ`. -/
theorem integerDegrees_not_covered (s : Finset (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ∃ g, ∀ a ∈ s, g - a ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := by
  classical
  obtain ⟨M, hM⟩ := Infinite.exists_notMem_finset (s.image fun a => a.out.im)
  refine ⟨QuotientAddGroup.mk (Complex.I * M), fun a ha ⟨n, hn⟩ => hM ?_⟩
  refine Finset.mem_image.2 ⟨a, ha, ?_⟩
  rw [← QuotientAddGroup.out_eq' a, ← QuotientAddGroup.mk_sub] at hn
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hn)
  have := congrArg Complex.im hj
  simp [zsmul_eq_mul] at this
  linarith

/-! ### The orbits outside the integers -/

/-- The one-dimensional module of weight `m r` carries `V_α` to `V_(α + m r)`. -/
theorem nonempty_lineModule_tensor_iso {α : ℂ} (hα : α ∈ typicalParameters r) (m : ℤ) :
    Nonempty (highestWeightModule r (α + m * r) ≅ lineModule r m ⊗ highestWeightModule r α) := by
  set o : Fin r := ⟨0, NeZero.pos r⟩
  set v : (lineModule r m ⊗ highestWeightModule r α).obj :=
    ((1 : ℂ) ⊗ₜ[ℂ] (Pi.single o 1 : Fin r → ℂ) : ℂ ⊗[ℂ] (Fin r → ℂ))
  have hv : v ∈ weightSpace (lineModule r m ⊗ highestWeightModule r α).obj
      (hwWeight r (α + m * r) (0 : ℕ)) := by
    have h := tmul_mem_weightSpace (mem_weightSpace_lineModule m (1 : ℂ))
      (single_mem_weightSpace α o)
    rwa [show (m : ℂ) * r + hwWeight r α o = hwWeight r (α + m * r) (0 : ℕ) by
      simp only [hwWeight, o]; push_cast; ring] at h
  have hE0 : (highestWeightModule r α).obj.action E (Pi.single o 1 : Fin r → ℂ) =
      (0 : Fin r → ℂ) := by
    refine (highestWeightModule_E _).trans (funext fun i => ?_)
    by_cases hi : (i : ℕ) + 1 < r
    · rw [hwE_apply _ _ i hi, Pi.single_eq_of_ne (fun h => Nat.succ_ne_zero _ (congrArg Fin.val h)),
          mul_zero]
      rfl
    · exact hwE_apply_last _ _ i (by omega)
  have hEv : (lineModule r m ⊗ highestWeightModule r α).obj.action E v = 0 := by
    show FinDimModule.tensorAction (lineModule r m).obj (highestWeightModule r α).obj E v = 0
    simp only [FinDimModule.tensorAction, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_E,
      map_add, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, map_one,
      LinearMap.add_apply]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · exact (congrArg _ hE0).trans (TensorProduct.tmul_zero _ _)
    · exact (congrArg (· ⊗ₜ[ℂ] _) (lineModule_action_E m _)).trans (TensorProduct.zero_tmul _ _)
  have hv0 : v ≠ 0 := fun h => by
    have h' : ((1 : ℂ) ⊗ₜ[ℂ] (Pi.single o 1 : Fin r → ℂ) : ℂ ⊗[ℂ] (Fin r → ℂ)) = 0 := h
    have := congrFun (congrArg (TensorProduct.lid ℂ (Fin r → ℂ)) h') o
    rw [TensorProduct.lid_tmul, one_smul, map_zero, Pi.single_eq_same] at this
    exact one_ne_zero (α := ℂ) this
  set f := highestMap v hv hEv
  have hf : f ≠ 0 := fun h => hv0 (by
    have e := highestMap_single v hv hEv o
    rw [show highestMap v hv hEv = 0 from h] at e
    rw [pow_zero, map_one, Module.End.one_apply] at e
    exact e.symm)
  have hinj := injective_of_ne_zero (α := α + m * r) (hα.imp
    (fun h n e => h (n - m * r) (by push_cast; linear_combination e))
    fun ⟨k, e⟩ => ⟨k + m, by push_cast; linear_combination e⟩) hf
  have hbij : Function.Bijective (linearMap f) := ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℂ (Fin r → ℂ) = Module.finrank ℂ (ℂ ⊗[ℂ] (Fin r → ℂ)) by
        simp)).1 hinj⟩
  have := isIso_of_bijective hbij
  exact ⟨asIso f⟩

omit [r.AtLeastTwo] in
lemma periodicity_weight (k : ℤ) :
    ((if Even r then k else 2 * k : ℤ) : ℂ) * r = 2 * ((halfOrder r * k : ℤ) : ℂ) := by
  rw [halfOrder]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [show (j + j) / 2 = j by omega]
    push_cast; ring
  · push_cast; ring

omit [r.AtLeastTwo] in
lemma ne_intCast_of_degree {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (t : ℤ) (n : ℤ) :
    g.out - ((r : ℂ) - 1) + 2 * t ≠ n := fun h => hg ⟨n + r - 1 - 2 * t, by
      refine Eq.trans (congrArg QuotientAddGroup.mk ?_) g.out_eq'
      push_cast; linear_combination -h⟩

lemma weightDegree_highestWeightModule {α : ℂ}
    (h : (QuotientAddGroup.mk (hwWeight r α 0) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) :
    weightDegree g (highestWeightModule r α) := by
  refine weightDegree_of_iSup (eq_top_iff.2 fun x _ => ?_)
  have H : ∀ (q : Submodule ℂ (Fin r → ℂ)), (∀ i, Pi.single i 1 ∈ q) →
      ∀ v : Fin r → ℂ, v ∈ q := fun q hq v => by
    rw [← (Pi.basisFun ℂ (Fin r)).sum_repr v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by simpa using hq i)
  have H' : ∀ i : Fin r, ((Pi.single i 1 : Fin r → ℂ) : (highestWeightModule r α).obj) ∈
      ⨆ (μ : ℂ) (_ : QuotientAddGroup.mk μ = g), weightSpace (highestWeightModule r α).obj μ :=
    fun i => le_iSup₂ (f := fun μ (_ : (QuotientAddGroup.mk μ : ℂ ⧸ _) = g) =>
      weightSpace (highestWeightModule r α).obj μ) (hwWeight r α i) ?_ (single_mem_weightSpace α i)
  · exact H _ H' x
  rw [← h]
  exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨i, by simp [hwWeight]; ring⟩)

/-- In a degree outside the integers the modules `V_(a + 2 i)`, `i < r'`, with
`a = g - (r - 1)`, meet each orbit of the periodicity objects exactly once. -/
theorem existsUnique_orbit_periodicity {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hg : g ∉ Set.range fun n : ℤ =>
      (QuotientAddGroup.mk (n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    (∀ i : Fin (halfOrder r), weightDegree (r := r) g
        (highestWeightModule r (g.out - ((r : ℂ) - 1) + 2 * (i : ℕ)))) ∧
      ∀ V, HasScalarEnd_o ℂ V → weightDegree (r := r) g V → ∃! i : Fin (halfOrder r), ∃ z : ℤ,
        Nonempty (V ≅ (periodicity r).obj ⟨z⟩ ⊗
          highestWeightModule r (g.out - ((r : ℂ) - 1) + 2 * (i : ℕ))) := by
  set a : ℂ := g.out - ((r : ℂ) - 1) with ha
  refine ⟨fun i => ?_, fun V hV hVg => ?_⟩
  · refine weightDegree_highestWeightModule (Eq.trans (QuotientAddGroup.eq.2
      (AddSubgroup.mem_zmultiples_iff.2 ⟨-(i : ℕ), ?_⟩)) g.out_eq')
    simp [hwWeight, ha]; ring
  obtain ⟨α, -, ⟨e⟩⟩ := exists_iso_highestWeightModule (noIntegralWeight_of_weightDegree hg hVg)
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, a + 2 * t = α := by
    have hw : weightSpace V.obj (hwWeight r α (0 : ℕ)) ≠ ⊥ := by
      refine (Submodule.ne_bot_iff _).2 ⟨_,
        linearMap_mem_weightSpace e.inv (single_mem_weightSpace α ⟨0, NeZero.pos r⟩), fun h0 => ?_⟩
      have h1 : (linearMap e.hom (linearMap e.inv (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ)) :
          Fin r → ℂ) = (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) :=
        congrArg (fun f => (linearMap f (Pi.single ⟨0, NeZero.pos r⟩ 1 : Fin r → ℂ) : Fin r → ℂ))
          e.inv_hom_id
      rw [h0, map_zero] at h1
      exact one_ne_zero (α := ℂ) ((Pi.single_eq_same (M := fun _ : Fin r => ℂ) _ 1).symm.trans
        (congrFun h1 ⟨0, NeZero.pos r⟩).symm)
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 ((g.out_eq').trans (hVg _ hw).symm))
    refine ⟨j, ?_⟩
    simp only [zsmul_eq_mul, hwWeight, Nat.cast_zero] at hj
    rw [ha]; linear_combination hj
  set N : ℤ := (halfOrder r : ℤ) with hN
  have hN0 : 0 < N := by
    have := Nat.AtLeastTwo.prop (n := r)
    rw [hN, halfOrder]; split_ifs <;> omega
  have key : ∀ (i : Fin (halfOrder r)) (z : ℤ),
      Nonempty (highestWeightModule r (a + 2 * ((i : ℕ) + N * z : ℤ)) ≅
        (periodicity r).obj ⟨z⟩ ⊗ highestWeightModule r (a + 2 * (i : ℕ))) := fun i z => by
    obtain ⟨f⟩ := nonempty_lineModule_tensor_iso (r := r) (α := a + 2 * (i : ℕ))
      (.inl fun n => by simpa using ne_intCast_of_degree hg (i : ℕ) n) (if Even r then z else 2 * z)
    refine ⟨eqToIso (congrArg (highestWeightModule r) ?_) ≪≫ f⟩
    rw [periodicity_weight, hN]; push_cast; ring
  have hlt : (t % N).toNat < halfOrder r := by
    have h1 := Int.emod_nonneg t hN0.ne'
    have h2 := Int.emod_lt_of_pos t hN0
    omega
  refine ⟨⟨_, hlt⟩, ⟨t / N, ?_⟩, ?_⟩
  · obtain ⟨f⟩ := key ⟨_, hlt⟩ (t / N)
    refine ⟨e ≪≫ eqToIso (congrArg (fun s : ℤ => highestWeightModule r (a + 2 * s)) ?_) ≪≫ f⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg t hN0.ne'), Int.emod_add_mul_ediv]
  · rintro j ⟨z, ⟨f⟩⟩
    obtain ⟨f'⟩ := key j z
    have h := eq_of_highestWeightModule_iso (e.symm ≪≫ f ≪≫ f'.symm)
    have ht : t = (j : ℕ) + N * z := by
      have : (t : ℂ) = (((j : ℕ) + N * z : ℤ) : ℂ) :=
          mul_left_cancel₀ two_ne_zero (add_left_cancel h)
      exact Int.cast_injective this
    refine Fin.ext ?_
    show (j : ℕ) = (t % N).toNat
    rw [ht, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega)
      (by rw [hN]; exact_mod_cast j.isLt), Int.toNat_natCast]

end UnrolledWeightModule

end Canon
