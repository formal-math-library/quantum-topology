import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.HighestVectors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Semisimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Subobjects

/-!
# Additive functions of weight modules depend on the weights alone

An irreducible weight module is fixed by its highest weight, so the dimensions of the weight
spaces fix the composition factors: a number attached to weight modules that is additive on
submodules and quotients satisfies every linear relation that the dimensions satisfy.

## Main definitions

* `Canon.UnrolledWeightModule.weightDim`, `Canon.UnrolledWeightModule.IsIrreducible`

## Main results

* `Canon.UnrolledWeightModule.sum_mul_eq_zero_of_weightDim`
-/

noncomputable section

open CategoryTheory MonoidalCategory Module

namespace Canon.UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo]

/-- The dimension of a weight space. -/
def weightDim (X : UnrolledWeightModule r) (μ : ℂ) : ℕ := finrank ℂ (weightSpace X.obj μ)

variable {X Y : UnrolledWeightModule r}

/-- A stable subspace as a weight module. -/
abbrev subObject (p : Submodule ℂ X.obj) (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p,
    X.obj.action u x ∈ p) :
    UnrolledWeightModule r :=
  ⟨subModule p hp,
    isWeightModule_subModule p hp X.property⟩

/-- The quotient by a stable subspace as a weight module. -/
abbrev quotientObject (p : Submodule ℂ X.obj) (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p,
    X.obj.action u x ∈ p) :
    UnrolledWeightModule r :=
  ⟨quotientModule p hp,
    isWeightModule_quotientModule p hp X.property⟩

/-- The projection to a weight space. -/
def weightProjection (X : UnrolledWeightModule r) (μ : ℂ) : Module.End ℂ X.obj :=
  letI := Classical.decEq ℂ
  eigenMap (X.obj.action H) fun ν => if ν = μ then 1 else 0

theorem weightProjection_of_mem {μ ν : ℂ} {x : X.obj} (hx : x ∈ weightSpace X.obj ν) :
    weightProjection X μ x = if ν = μ then x else 0 := by
  rw [weightProjection, eigenMap_apply (mem_weightSpace.1 hx)]
  split_ifs <;> simp

theorem weightProjection_mem (μ : ℂ) (x : X.obj) :
    weightProjection X μ x ∈ weightSpace X.obj μ := by
  induction (X.property.1 ▸ Submodule.mem_top : x ∈ ⨆ ν, weightSpace X.obj ν) using
      Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mem ν y hy =>
    rw [weightProjection_of_mem hy]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _

/-- The projection to a quotient. -/
def quotientMap (p : Submodule ℂ X.obj) (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p,
    X.obj.action u x ∈ p) :
    X.obj →ₗ[ℂ] (quotientObject p hp).obj :=
  p.mkQ

theorem quotientMap_action (p : Submodule ℂ X.obj) (hp : ∀ u : UnrolledQuantumGroup.Carrier r,
    ∀ x ∈ p, X.obj.action u x ∈ p)
    (u : UnrolledQuantumGroup.Carrier r) (x : X.obj) :
    quotientMap p hp (X.obj.action u x) = (quotientObject p hp).obj.action u (quotientMap p hp x) :=
  rfl

/-- A weight space of a quotient is the image of that of the module. -/
theorem map_weightSpace_quotientMap (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p) (μ : ℂ) :
    (weightSpace X.obj μ).map (quotientMap p hp) = weightSpace (quotientObject p hp).obj μ := by
  have hmem : ∀ ν, ∀ x ∈ weightSpace X.obj ν,
      quotientMap p hp x ∈ weightSpace (quotientObject p hp).obj ν := fun ν x hx =>
    mem_weightSpace.2 (by rw [← quotientMap_action, mem_weightSpace.1 hx, map_smul])
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (hmem μ)) fun y hy => ?_
  obtain ⟨x, rfl⟩ : ∃ x, quotientMap p hp x = y := Submodule.mkQ_surjective p y
  refine ⟨weightProjection X μ x, weightProjection_mem μ x, ?_⟩
  refine Eq.trans ?_ ((weightProjection_of_mem hy).trans (if_pos rfl))
  refine LinearMap.congr_fun (linearMap_ext_of_iSup X.property.1
    (f := quotientMap p hp ∘ₗ weightProjection X μ)
    (g := weightProjection (quotientObject p hp) μ ∘ₗ quotientMap p hp) fun ν w hw => ?_) x
  simp only [LinearMap.comp_apply, weightProjection_of_mem hw,
    weightProjection_of_mem (hmem ν w hw)]
  split_ifs <;> simp

/-- The dimensions of the weight spaces are additive. -/
theorem weightDim_add (p : Submodule ℂ X.obj) (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p,
    X.obj.action u x ∈ p) (μ : ℂ) :
    weightDim X μ = weightDim (subObject p hp) μ + weightDim (quotientObject p hp) μ := by
  let f : weightSpace X.obj μ →ₗ[ℂ] (quotientObject p hp).obj :=
    quotientMap p hp ∘ₗ (weightSpace X.obj μ).subtype
  have hk : ∀ x : weightSpace X.obj μ, x ∈ LinearMap.ker f ↔ (x : X.obj) ∈ p := fun x =>
    LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero p)
  let e : weightSpace (subObject p hp).obj μ ≃ₗ[ℂ] LinearMap.ker f :=
    { toFun := fun x => ⟨⟨(show p from x.1).1,
          mem_weightSpace.2 (congrArg Subtype.val (mem_weightSpace.1 x.2))⟩,
          (hk _).2 (show p from x.1).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨(⟨y.1.1, (hk y.1).1 y.2⟩ : p),
        mem_weightSpace.2 (Subtype.ext (mem_weightSpace.1 y.1.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hr : LinearMap.range f = (weightSpace X.obj μ).map (quotientMap p hp) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [weightDim, ← f.finrank_range_add_finrank_ker, hr, map_weightSpace_quotientMap p hp μ,
    ← e.finrank_eq, add_comm]
  rfl

/-- A weight module with no submodules but the trivial ones. -/
def IsIrreducible (X : UnrolledWeightModule r) : Prop :=
  Nontrivial X.obj ∧ ∀ p : Submodule ℂ X.obj, (∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p,
  X.obj.action u x ∈ p) → p = ⊥ ∨ p = ⊤

omit [r.AtLeastTwo] in
/-- A subspace stable under the generators is stable. -/
theorem stable_of_generators {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ V) (p : Submodule ℂ V)
    (hE : ∀ x ∈ p, a E x ∈ p) (hF : ∀ x ∈ p, a F x ∈ p) (hH : ∀ x ∈ p, a H x ∈ p)
    (hK : ∀ x ∈ p, a K x ∈ p) (hKinv : ∀ x ∈ p, a Kinv x ∈ p) :
    ∀ u, ∀ x ∈ p, a u x ∈ p := by
  intro u
  have hu : u ∈ Algebra.adjoin ℂ ({E, F, H, K, Kinv} : Set (UnrolledQuantumGroup.Carrier r)) := by
    rw [adjoin_generators]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> assumption
  | algebraMap c =>
    intro x hx
    simpa using p.smul_mem c hx
  | add u v _ _ hu hv =>
    intro x hx
    simpa using p.add_mem (hu x hx) (hv x hx)
  | mul u v _ _ hu hv =>
    intro x hx
    simpa using hu _ (hv x hx)

/-- A highest vector of weight `l`: a weight vector killed by `E`. -/
def IsHighest (X : UnrolledWeightModule r) (l : ℂ) (v : X.obj) : Prop :=
  v ∈ weightSpace X.obj l ∧ v ≠ 0 ∧ X.obj.action E v = 0

/-- A module that is not zero has a highest vector. -/
theorem exists_isHighest (hX : Nontrivial X.obj) : ∃ l v, IsHighest X l v := by
  classical
  set S := (Module.End.finite_hasEigenvalue (X.obj.action H)).toFinset
  obtain ⟨x, hx⟩ := exists_ne (0 : X.obj)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine hx ?_
    have h1 := LinearMap.congr_fun (sum_eigenMap_single X.property.1) x
    rw [show (Module.End.finite_hasEigenvalue (X.obj.action H)).toFinset = ∅ from h] at h1
    simpa using h1.symm
  obtain ⟨l, hl, hmax⟩ := S.exists_max_image Complex.re hS
  obtain ⟨v, hv⟩ := (Set.Finite.mem_toFinset _).1 hl |>.exists_hasEigenvector
  refine ⟨l, v, hv.1, hv.2, ?_⟩
  by_contra hE
  have h2 : (X.obj.action H).HasEigenvalue (l + 2) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨E_mem_weightSpace hv.1, hE⟩
  have := hmax (l + 2) ((Set.Finite.mem_toFinset _).2 h2)
  norm_num at this

variable {l : ℂ} {v : X.obj} {w : Y.obj}

/-- The pairs of the lowered vectors of two highest vectors of the same weight are stable. -/
theorem pairSpan_stable (hv : IsHighest X l v) (hw : IsHighest Y l w) :
    ∀ u, ∀ z ∈ Submodule.span ℂ (Set.range fun n : ℕ =>
        (X.obj.action (F ^ n) v, Y.obj.action (F ^ n) w)),
      (X.obj.action u z.1, Y.obj.action u z.2) ∈ Submodule.span ℂ (Set.range fun n : ℕ =>
        (X.obj.action (F ^ n) v, Y.obj.action (F ^ n) w)) := by
  set M := Submodule.span ℂ (Set.range fun n : ℕ =>
    (X.obj.action (F ^ n) v, Y.obj.action (F ^ n) w)) with hM
  let a : UnrolledQuantumGroup.Carrier r →ₐ[ℂ] Module.End ℂ (X.obj × Y.obj) :=
    AlgHom.ofLinearMap ((LinearMap.prodMapLinear ℂ X.obj Y.obj X.obj Y.obj ℂ) ∘ₗ
        (X.obj.action.toLinearMap.prod Y.obj.action.toLinearMap))
      (LinearMap.ext fun z => by simp) fun g h => LinearMap.ext fun z => by simp
  have ha : ∀ g z, a g z = (X.obj.action g z.1, Y.obj.action g z.2) := fun g z => rfl
  have hgen : ∀ g, (∀ n : ℕ, a g (X.obj.action (F ^ n) v, Y.obj.action (F ^ n) w) ∈ M) →
      ∀ z ∈ M, a g z ∈ M := fun g hg z hz => by
    refine (Submodule.span_le (p := M.comap (a g))).2 ?_ hz
    rintro _ ⟨n, rfl⟩
    exact hg n
  have hmem : ∀ n : ℕ, (X.obj.action (F ^ n) v, Y.obj.action (F ^ n) w) ∈ M := fun n =>
    Submodule.subset_span ⟨n, rfl⟩
  intro u z hz
  rw [← ha]
  refine stable_of_generators a M ?_ ?_ ?_ ?_ ?_ u z hz <;> refine hgen _ fun n => ?_ <;> rw [ha]
  · rcases n with _ | n
    · simp [hv.2.2, hw.2.2]
      exact zero_mem M
    · rw [E_F_pow_highest X.property hv.1 hv.2.2, E_F_pow_highest Y.property hw.1 hw.2.2,
        ← Prod.smul_mk]
      exact M.smul_mem _ (hmem n)
  · have e : ∀ Z : UnrolledWeightModule r, ∀ z : Z.obj,
        Z.obj.action F (Z.obj.action (F ^ n) z) = Z.obj.action (F ^ (n + 1)) z := fun Z z => by
      rw [pow_succ', map_mul]; rfl
    rw [e, e]
    exact hmem (n + 1)
  · rw [mem_weightSpace.1 (F_pow_mem_weightSpace hv.1 n),
      mem_weightSpace.1 (F_pow_mem_weightSpace hw.1 n), ← Prod.smul_mk]
    exact M.smul_mem _ (hmem n)
  · rw [X.property.2 _ _ (F_pow_mem_weightSpace hv.1 n),
      Y.property.2 _ _ (F_pow_mem_weightSpace hw.1 n), ← Prod.smul_mk]
    exact M.smul_mem _ (hmem n)
  · rw [X.property.action_Kinv (F_pow_mem_weightSpace hv.1 n),
      Y.property.action_Kinv (F_pow_mem_weightSpace hw.1 n), ← Prod.smul_mk]
    exact M.smul_mem _ (hmem n)

/-- An irreducible module is spanned by the lowered vectors of a highest one. -/
theorem span_F_pow_eq_top (hX : IsIrreducible X) (hv : IsHighest X l v) :
    Submodule.span ℂ (Set.range fun n : ℕ => X.obj.action (F ^ n) v) = ⊤ := by
  set p := Submodule.span ℂ (Set.range fun n : ℕ => X.obj.action (F ^ n) v)
  have e : p = (Submodule.span ℂ (Set.range fun n : ℕ =>
      (X.obj.action (F ^ n) v, X.obj.action (F ^ n) v))).map (LinearMap.fst ℂ X.obj X.obj) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  refine (hX.2 p fun u x hx => ?_).resolve_left fun h => hv.2.1 ?_
  · rw [e] at hx ⊢
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨_, pairSpan_stable hv hv u z hz, rfl⟩
  · have : X.obj.action (F ^ 0) v ∈ p := Submodule.subset_span ⟨0, rfl⟩
    simpa [h] using this

/-- The weights of an irreducible module lie under the highest one, whose space is a line. -/
theorem weightProjection_span (hX : IsIrreducible X) (hv : IsHighest X l v) (x : X.obj) :
    (∃ c : ℂ, weightProjection X l x = c • v) ∧
      ∀ μ, (∀ n : ℕ, μ ≠ l - 2 * n) → weightProjection X μ x = 0 := by
  have hx : x ∈ Submodule.span ℂ (Set.range fun n : ℕ => X.obj.action (F ^ n) v) := by
    rw [span_F_pow_eq_top hX hv]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    have hn := F_pow_mem_weightSpace hv.1 n
    refine ⟨?_, fun μ hμ => ?_⟩
    · rcases n with _ | n
      · exact ⟨1, by simp [weightProjection_of_mem hv.1]⟩
      · refine ⟨0, ?_⟩
        rw [weightProjection_of_mem hn, zero_smul, if_neg]
        simp [Nat.cast_add_one_ne_zero]
    · rw [weightProjection_of_mem hn, if_neg (fun h => hμ n h.symm)]
  | zero => exact ⟨⟨0, by simp⟩, fun μ _ => map_zero _⟩
  | add y z _ _ hy hz =>
    obtain ⟨⟨a, ha⟩, hy'⟩ := hy
    obtain ⟨⟨b, hb⟩, hz'⟩ := hz
    exact ⟨⟨a + b, by rw [map_add, ha, hb, add_smul]⟩,
      fun μ hμ => by rw [map_add, hy' μ hμ, hz' μ hμ, add_zero]⟩
  | smul c y _ hy =>
    obtain ⟨⟨a, ha⟩, hy'⟩ := hy
    exact ⟨⟨c * a, by rw [map_smul, ha, smul_smul]⟩,
      fun μ hμ => by rw [map_smul, hy' μ hμ, smul_zero]⟩

theorem weightDim_highest (hX : IsIrreducible X) (hv : IsHighest X l v) : weightDim X l = 1 := by
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h => ?_)
  · refine finrank_le_one (⟨v, hv.1⟩ : weightSpace X.obj l) fun x => ?_
    obtain ⟨c, hc⟩ := (weightProjection_span hX hv x.1).1
    rw [weightProjection_of_mem x.2, if_pos rfl] at hc
    exact ⟨c, Subtype.ext hc.symm⟩
  · exact hv.2.1 ((Submodule.mem_bot ℂ).1 (Submodule.finrank_eq_zero.1 h ▸ hv.1))

theorem weightDim_eq_zero (hX : IsIrreducible X) (hv : IsHighest X l v) {μ : ℂ}
    (hμ : ∀ n : ℕ, μ ≠ l - 2 * n) : weightDim X μ = 0 := by
  refine Submodule.finrank_eq_zero.2 (Submodule.eq_bot_iff _ |>.2 fun x hx => ?_)
  have := (weightProjection_span hX hv x).2 μ hμ
  rwa [weightProjection_of_mem hx, if_pos rfl] at this

/-- Irreducible modules with the same highest weight are isomorphic. -/
theorem nonempty_iso_of_isHighest (hX : IsIrreducible X) (hY : IsIrreducible Y)
    (hv : IsHighest X l v) (hw : IsHighest Y l w) : Nonempty (X ≅ Y) := by
  set M := Submodule.span ℂ (Set.range fun n : ℕ =>
    (X.obj.action (F ^ n) v, Y.obj.action (F ^ n) w)) with hM
  have hstable := pairSpan_stable hv hw
  rw [← hM] at hstable
  have hvw : (v, w) ∈ M := by
    refine Submodule.subset_span ⟨0, ?_⟩
    simp
  have hproj : ∀ z ∈ M, ∃ c : ℂ, weightProjection X l z.1 = c • v ∧
      weightProjection Y l z.2 = c • w := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n, rfl⟩ := hy
      rcases n with _ | n
      · exact ⟨1, by simp [weightProjection_of_mem hv.1], by simp [weightProjection_of_mem hw.1]⟩
      · refine ⟨0, ?_, ?_⟩
        · rw [weightProjection_of_mem (F_pow_mem_weightSpace hv.1 (n + 1)), zero_smul, if_neg]
          simp [Nat.cast_add_one_ne_zero]
        · rw [weightProjection_of_mem (F_pow_mem_weightSpace hw.1 (n + 1)), zero_smul, if_neg]
          simp [Nat.cast_add_one_ne_zero]
    | zero => exact ⟨0, by simp, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, ha'⟩ := hy
      obtain ⟨b, hb, hb'⟩ := hz
      exact ⟨a + b, by rw [Prod.fst_add, map_add, ha, hb, add_smul],
        by rw [Prod.snd_add, map_add, ha', hb', add_smul]⟩
    | smul c y _ hy =>
      obtain ⟨a, ha, ha'⟩ := hy
      exact ⟨c * a, by rw [Prod.smul_fst, map_smul, ha, smul_smul],
        by rw [Prod.smul_snd, map_smul, ha', smul_smul]⟩
  have inj₁ : ∀ z ∈ M, z.1 = 0 → z.2 = 0 := fun z hz h => by
    let q : Submodule ℂ Y.obj := M.comap (LinearMap.inr ℂ X.obj Y.obj)
    refine (hY.2 q fun u y hy => ?_).elim (fun hq => ?_) fun hq => absurd ?_ hw.2.1
    · show (0, Y.obj.action u y) ∈ M
      simpa using hstable u _ hy
    · have : z.2 ∈ q := show (0, z.2) ∈ M by rwa [← h]
      simpa [hq] using this
    · have : w ∈ q := hq ▸ trivial
      obtain ⟨c, h1, h2⟩ := hproj _ (show (0, w) ∈ M from this)
      rw [weightProjection_of_mem hw.1, if_pos rfl] at h2
      rw [map_zero] at h1
      rw [h2, (smul_eq_zero.1 h1.symm).resolve_right hv.2.1, zero_smul]
  have inj₂ : ∀ z ∈ M, z.2 = 0 → z.1 = 0 := fun z hz h => by
    let q : Submodule ℂ X.obj := M.comap (LinearMap.inl ℂ X.obj Y.obj)
    refine (hX.2 q fun u y hy => ?_).elim (fun hq => ?_) fun hq => absurd ?_ hv.2.1
    · show (X.obj.action u y, 0) ∈ M
      simpa using hstable u _ hy
    · have : z.1 ∈ q := show (z.1, 0) ∈ M by rwa [← h]
      simpa [hq] using this
    · have : v ∈ q := hq ▸ trivial
      obtain ⟨c, h1, h2⟩ := hproj _ (show (v, 0) ∈ M from this)
      rw [weightProjection_of_mem hv.1, if_pos rfl] at h1
      rw [map_zero] at h2
      rw [h1, (smul_eq_zero.1 h2.symm).resolve_right hw.2.1, zero_smul]
  let f₁ : M →ₗ[ℂ] X.obj := LinearMap.fst ℂ X.obj Y.obj ∘ₗ M.subtype
  let f₂ : M →ₗ[ℂ] Y.obj := LinearMap.snd ℂ X.obj Y.obj ∘ₗ M.subtype
  have b₁ : Function.Bijective f₁ := by
    refine ⟨(injective_iff_map_eq_zero f₁).2 fun z h => Subtype.ext (Prod.ext h (inj₁ z.1 z.2 h)),
      LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)⟩
    rw [← span_F_pow_eq_top hX hv, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨_, Submodule.subset_span ⟨n, rfl⟩⟩, rfl⟩
  have b₂ : Function.Bijective f₂ := by
    refine ⟨(injective_iff_map_eq_zero f₂).2 fun z h => Subtype.ext (Prod.ext (inj₂ z.1 z.2 h) h),
      LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)⟩
    rw [← span_F_pow_eq_top hY hw, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨_, Submodule.subset_span ⟨n, rfl⟩⟩, rfl⟩
  let e : X.obj ≃ₗ[ℂ] Y.obj :=
    (LinearEquiv.ofBijective f₁ b₁).symm.trans (LinearEquiv.ofBijective f₂ b₂)
  have he : ∀ u x, e (X.obj.action u x) = Y.obj.action u (e x) := fun u x => by
    obtain ⟨z, rfl⟩ := b₁.2 x
    have hz : (LinearEquiv.ofBijective f₁ b₁).symm (f₁ z) = z :=
      (LinearEquiv.ofBijective f₁ b₁).symm_apply_apply z
    let z' : M := ⟨_, hstable u z.1 z.2⟩
    show f₂ ((LinearEquiv.ofBijective f₁ b₁).symm (f₁ z')) =
      Y.obj.action u (f₂ ((LinearEquiv.ofBijective f₁ b₁).symm (f₁ z)))
    have hz' : (LinearEquiv.ofBijective f₁ b₁).symm (f₁ z') = z' :=
      (LinearEquiv.ofBijective f₁ b₁).symm_apply_apply z'
    rw [hz', hz]
    rfl
  have he' : ∀ u y, e.symm (Y.obj.action u y) = X.obj.action u (e.symm y) := fun u y =>
    e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])
  exact ⟨{ hom := ObjectProperty.homMk ⟨FGModuleCat.ofHom e.toLinearMap,
    fun u => LinearMap.ext (he u)⟩
           inv := ObjectProperty.homMk ⟨FGModuleCat.ofHom e.symm.toLinearMap,
           fun u => LinearMap.ext (he' u)⟩
           hom_inv_id := eq_of_linearMap_eq (LinearMap.ext fun x => e.symm_apply_apply x)
           inv_hom_id := eq_of_linearMap_eq (LinearMap.ext fun y => e.apply_symm_apply y) }⟩

section Additive

variable {F : UnrolledWeightModule r → ℂ} (hiso : ∀ X Y, (X ≅ Y) → F X = F Y)
  (hadd : ∀ (X : UnrolledWeightModule r) (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p),
    F X = F (subObject p hp) + F (quotientObject p hp))

include hiso hadd in
/-- An additive number and the dimensions are sums over the same irreducible modules. -/
theorem exists_decomposition (X : UnrolledWeightModule r) :
    ∃ s : Multiset ℂ, ∀ S : ℂ → UnrolledWeightModule r,
      (∀ l, (∃ (Z : UnrolledWeightModule r) (v : Z.obj), IsIrreducible Z ∧ IsHighest Z l v) →
        IsIrreducible (S l) ∧ ∃ v, IsHighest (S l) l v) →
      (∀ l ∈ s, ∃ (Z : UnrolledWeightModule r) (v : Z.obj), IsIrreducible Z ∧ IsHighest Z l v) ∧
      F X = (s.map fun l => F (S l)).sum ∧
      ∀ μ, weightDim X μ = (s.map fun l => weightDim (S l) μ).sum := by
  induction hd : finrank ℂ X.obj using Nat.strong_induction_on generalizing X with
  | _ d ih =>
  rcases subsingleton_or_nontrivial X.obj with h | h
  · refine ⟨0, fun S _ => ⟨by simp, ?_, fun μ => ?_⟩⟩
    · let p : Submodule ℂ X.obj := ⊥
      have hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p :=
        fun u x _ => by
        rw [Subsingleton.elim (X.obj.action u x) 0]; exact zero_mem _
      have e : ∀ Z : UnrolledWeightModule r, Subsingleton Z.obj → Nonempty (Z ≅ X) :=
        fun Z hZ => ⟨{ hom := 0, inv := 0
                       hom_inv_id := eq_of_linearMap_eq
                         (LinearMap.ext fun _ => Subsingleton.elim _ _)
                       inv_hom_id :=
                         eq_of_linearMap_eq (LinearMap.ext fun _ => Subsingleton.elim _ _) }⟩
      have := hadd X p hp
      rw [hiso _ _ (e (subObject p hp) (inferInstanceAs (Subsingleton p))).some,
        hiso _ _ (e (quotientObject p hp) (inferInstanceAs (Subsingleton (X.obj ⧸ p)))).some]
        at this
      simpa using this
    · simp [weightDim, Subsingleton.elim (weightSpace X.obj μ) ⊥]
  by_cases hirr : IsIrreducible X
  · obtain ⟨l, v, hv⟩ := exists_isHighest h
    refine ⟨{l}, fun S hS => ?_⟩
    have hl : ∀ m ∈ ({l} : Multiset ℂ), ∃ (Z : UnrolledWeightModule r) (v : Z.obj),
        IsIrreducible Z ∧ IsHighest Z m v := by
      intro m hm
      rw [Multiset.mem_singleton] at hm
      exact ⟨X, hm ▸ ⟨v, hirr, hv⟩⟩
    obtain ⟨hirr', w, hw⟩ := hS l (hl l (Multiset.mem_singleton_self l))
    obtain ⟨i⟩ := nonempty_iso_of_isHighest hirr hirr' hv hw
    refine ⟨hl, by simpa using hiso _ _ i, fun μ => ?_⟩
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    let e : X.obj ≃ₗ[ℂ] (S l).obj :=
      { linearMap i.hom with
        invFun := linearMap i.inv
        left_inv := fun x => congrArg (fun k => linearMap k x) i.hom_inv_id
        right_inv := fun x => congrArg (fun k => linearMap k x) i.inv_hom_id }
    have hmap : (weightSpace X.obj μ).map e.toLinearMap = weightSpace (S l).obj μ := by
      ext y
      refine ⟨?_, fun hy => ⟨linearMap i.inv y, mem_weightSpace.2 ?_, e.right_inv y⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact mem_weightSpace.2 ((linearMap_comm i.hom H x).symm.trans
          ((congrArg (linearMap i.hom) (mem_weightSpace.1 hx)).trans (map_smul _ _ _)))
      · rw [← linearMap_comm, mem_weightSpace.1 hy, map_smul]
    rw [weightDim, weightDim, ← hmap]
    exact (LinearEquiv.finrank_map_eq e _).symm
  · obtain ⟨p, hp, hp0, hp1⟩ : ∃ p : Submodule ℂ X.obj, (∀ u : UnrolledQuantumGroup.Carrier r,
      ∀ x ∈ p, X.obj.action u x ∈ p) ∧
        p ≠ ⊥ ∧ p ≠ ⊤ := by
      simpa [IsIrreducible, h, not_or] using hirr
    have hq := Submodule.finrank_quotient_add_finrank p
    have hpos : 0 < finrank ℂ p := Nat.pos_of_ne_zero fun e => hp0 (Submodule.finrank_eq_zero.1 e)
    have hlt : finrank ℂ p < finrank ℂ X.obj := Submodule.finrank_lt hp1
    obtain ⟨s₁, h₁⟩ := ih _ (hd ▸ hlt) (subObject p hp) rfl
    obtain ⟨s₂, h₂⟩ := ih (finrank ℂ (X.obj ⧸ p)) (by omega) (quotientObject p hp) rfl
    refine ⟨s₁ + s₂, fun S hS => ?_⟩
    obtain ⟨a₁, b₁, c₁⟩ := h₁ S hS
    obtain ⟨a₂, b₂, c₂⟩ := h₂ S hS
    refine ⟨fun l hl => (Multiset.mem_add.1 hl).elim (a₁ l) (a₂ l), ?_, fun μ => ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add, ← b₁, ← b₂]; exact hadd X p hp
    · rw [Multiset.map_add, Multiset.sum_add, ← c₁, ← c₂]; exact weightDim_add p hp μ

include hiso hadd in
/-- **Additive numbers satisfy the relations of the weights.** -/
theorem sum_mul_eq_zero_of_weightDim {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (W : ι → UnrolledWeightModule r) (h : ∀ μ, ∑ i, a i * weightDim (W i) μ = 0) :
    ∑ i, a i * F (W i) = 0 := by
  classical
  let S : ℂ → UnrolledWeightModule r := fun l =>
    if hl : ∃ (Z : UnrolledWeightModule r) (v : Z.obj), IsIrreducible Z ∧ IsHighest Z l v then
      hl.choose else 𝟙_ _
  have hS : ∀ l, (∃ (Z : UnrolledWeightModule r) (v : Z.obj), IsIrreducible Z ∧ IsHighest Z l v) →
      IsIrreducible (S l) ∧ ∃ v, IsHighest (S l) l v := fun l hl => by
    rw [show S l = hl.choose from dif_pos hl]
    obtain ⟨v, h1, h2⟩ := hl.choose_spec
    exact ⟨h1, v, h2⟩
  choose s hs using fun i => exists_decomposition hiso hadd (W i)
  let T : Finset ℂ := Finset.univ.biUnion fun i => (s i).toFinset
  let b : ℂ → ℂ := fun l => ∑ i, a i * ((s i).count l : ℂ)
  have expand : ∀ (f : ℂ → ℂ) i, ((s i).map f).sum = ∑ l ∈ T, ((s i).count l : ℂ) * f l :=
    fun f i => by
      rw [Finset.sum_multiset_map_count]
      simp only [nsmul_eq_mul]
      refine Finset.sum_subset (fun l hl => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hl⟩)
        fun l _ hl => ?_
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hl)]
      simp
  have hrel : ∀ f : ℂ → ℂ, ∑ i, a i * ((s i).map f).sum = ∑ l ∈ T, b l * f l := fun f => by
    simp only [expand, Finset.mul_sum, b, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have hb : ∀ l ∈ T, b l = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨l, hl, hmax⟩ := (T.filter fun l => b l ≠ 0).exists_max_image Complex.re
      (by obtain ⟨l, hl, hl'⟩ := hne; exact ⟨l, by simp [hl, hl']⟩)
    rw [Finset.mem_filter] at hl
    refine hl.2 ?_
    have hzero := (h l).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [(hs i S hS).2.2 l, Nat.cast_multiset_sum, Multiset.map_map])
    rw [hrel] at hzero
    have hmem : ∀ m ∈ T, IsIrreducible (S m) ∧ ∃ v, IsHighest (S m) m v := fun m hm => by
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hm
      exact hS m ((hs i S hS).1 m (Multiset.mem_toFinset.1 hi))
    rw [Finset.sum_eq_single l] at hzero
    · obtain ⟨hirr, v, hv⟩ := hmem l hl.1
      simpa [weightDim_highest hirr hv] using hzero.symm
    · intro m hm hml
      by_cases hbm : b m = 0
      · simp [hbm]
      obtain ⟨hirr, v, hv⟩ := hmem m hm
      have hle := hmax m (Finset.mem_filter.2 ⟨hm, hbm⟩)
      simp only [Function.comp_apply]
      rw [weightDim_eq_zero hirr hv fun n e => ?_]
      · simp
      rcases n with _ | n
      · exact hml (by simpa using e.symm)
      · have := congrArg Complex.re e
        simp at this
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · simp [hl.1]
  calc ∑ i, a i * F (W i) = ∑ i, a i * ((s i).map fun l => F (S l)).sum :=
        Finset.sum_congr rfl fun i _ => by rw [(hs i S hS).2.1]
    _ = ∑ l ∈ T, b l * F (S l) := hrel _
    _ = 0 := Finset.sum_eq_zero fun l hl => by rw [hb l hl, zero_mul]

end Additive

end Canon.UnrolledWeightModule
