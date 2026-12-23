import Canon.Lemmas.Supplements.LevinWen.SplitIsometry
import Canon.Lemmas.FurtherNotions.LevinWen.FixedStates
import Canon.StringNet.SplitEdge.Witnesses.SplitAmplitude

/-!
# Copying the labels of whole links

A configuration of whole links shows one of split links, in which both halves of a link have its
label. We show that the Hamiltonian with split links preserves the span of these configurations and
that it is there, up to a phase for every configuration, the Hamiltonian with whole links.

## Main results

* `Supplements.LevinWen.exists_phase`: the matrix elements of the plaquette operators.
* `Supplements.LevinWen.exists_linearIsometry_halfConfig`: the Hamiltonians.
-/

universe v u t

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet DaggerCategory
  CombinatorialMapB FurtherNotions.LevinWen
open scoped Classical Matrix

section Phases

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C] {D V E F : Type t} [Fintype D]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- The spin in the middle of a link is stable if its label is copied to both halves. -/
theorem isStable_halvedConfig_halfConfig (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    (e : E) : IsStable (halvedConfig (halfConfig false c)) (Sum.inr e) :=
  isStable_halvedConfig_inr.2 fun h _ => congrArg (fun e => (c (Sum.inl e)).down) (Γ.edge_flip_eq h)

/-- A configuration of split links is copied from one of whole links if the spins in the middle of
the links are stable. -/
theorem exists_halfConfig_eq_of_isStable {x : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}
    (hx : ∀ e, IsStable (halvedConfig x) (Sum.inr e)) : ∃ c, halfConfig false c = x := by
  refine ⟨fun s => match s with
    | Sum.inl e => ⟨(x (Sum.inl (posDart Γ.dual o e))).down⟩
    | Sum.inr v => x (Sum.inr v), funext fun s => ?_⟩
  rcases s with h | v
  · refine congrArg ULift.up ?_
    rcases (Γ.edge_eq_iff h _).1 (posDart_spec Γ.dual o (Γ.edge h)).2.symm with h' | h'
    · exact congrArg (fun k => (x (Sum.inl k)).down) h'
    · exact (congrArg (fun k => (x (Sum.inl k)).down) h').trans
        (isStable_halvedConfig_inr.1 (hx _) h rfl)
  · rfl

/-- The plaquette operators relate copied labels as they relate the labels of whole links. -/
theorem locallyRelated_halfConfig {p : F} {c c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} :
    LocallyRelated p (halvedConfig (halfConfig false c)) (halvedConfig (halfConfig false c')) ↔
      LocallyRelated p c c' := by
  have hl : ∀ {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} {v : V},
      IsStable (halvedConfig (halfConfig false c)) (Sum.inl v) ↔ IsStable c v :=
    isStable_halvedConfig_inl
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun e he => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨h, rfl⟩ := Γ.edge_surjective e
      exact ULift.down_injective (congrArg ULift.down (h₁ h (mt plaquetteHasLink_halved.1 he)))
    · have h := h₂ (Sum.inl v) (mt plaquetteHasVertex_halved_inl.1 hv)
      exact spin_ext (congrArg Sigma.fst h) (congrArg (fun x : SplitEdgeSite C (halved Γ)
        (halvedOrientation o) (halvedFirst o first) false (Sum.inr (Sum.inl v)) => (x.2 : ℕ)) h)
    · exact (h₃ (Sum.inl v) (plaquetteHasVertex_halved_inl.2 hv)).imp hl.1 hl.1
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun h hh => ?_, ?_, ?_⟩
    · exact congrArg (fun i => ULift.up (ULift.down i)) (h₁ _ (mt plaquetteHasLink_halved.2 hh))
    · rintro (v | e) hv
      · exact congrArg (fun x : SplitEdgeSite C Γ o first false (Sum.inr v) =>
          (⟨x.1 ∘ oldDart v, Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W))
            (vertexWord_halved_inl o first v _).symm) x.2⟩ : SplitEdgeSite C (halved Γ)
              (halvedOrientation o) (halvedFirst o first) false (Sum.inr (Sum.inl v))))
          (h₂ v (mt plaquetteHasVertex_halved_inl.2 hv))
      · have he : Γ.edge (posDart Γ.dual o e) = e := (posDart_spec Γ.dual o e).2
        exact congrArg (fun i : ULift (SimpleClass C) => (⟨fun _ => i.down,
          Fin.cast (finrank_vertexWord_halved_inr o first e _).symm 0⟩ : SplitEdgeSite C (halved Γ)
            (halvedOrientation o) (halvedFirst o first) false (Sum.inr (Sum.inr e))))
          (h₁ _ fun h => hv (plaquetteHasVertex_halved_inr.2 (he ▸ h)))
    · rintro (v | e) hv
      · exact (h₃ v (plaquetteHasVertex_halved_inl.1 hv)).imp hl.2 hl.2
      · exact ⟨isStable_halvedConfig_halfConfig c e, isStable_halvedConfig_halfConfig c' e⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C] [DaggerCategory C]
  [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A unit vector at a vertex in the middle of a link is, up to a phase, the coevaluation divided by
the square root of the dimension of the label. -/
theorem exists_frame_eq_smul_cup (i : SimpleClass C) {W : C}
    (hW : W = i.out ⊗ (((i.out)ᘁ : C) ⊗ 𝟙_ C)) (h1 : Module.finrank ℂ (𝟙_ C ⟶ W) = 1)
    (j : Fin (Module.finrank ℂ (𝟙_ C ⟶ W))) : ∃ α : ℂ, HEq (B.1 W j) (α • cup i.out) ∧
      ‖α * Real.sqrt (PivotalCategoryB.scalarDim ℂ i.out).re‖ = 1 := by
  subst hW
  have := IsFusion.simple_unit ℂ C
  have hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal i
  have hcup : daggerInner (cup i.out) (cup i.out) = (PivotalCategoryB.scalarDim ℂ i.out).re := by
    have h := daggerInner_cup (𝟙 i.out)
    rw [id_whiskerRight, Category.comp_id] at h
    exact h.trans (Complex.ext rfl (Complex.pos_iff.1
      (scalarDim_pos IsUnitarySphericalFusion.isUnitaryPivotal i)).2.symm)
  have h0 : cup i.out ≠ 0 := fun h => hd.ne' (Complex.ofReal_injective (by
    rw [← hcup, h, daggerInner_zero_left, Complex.ofReal_zero]))
  obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 h1 (B.1 _ j)
  refine ⟨α, heq_of_eq hα.symm, ?_⟩
  have h := congrArg norm (daggerInner_frame B.1 B.2 _ j j)
  rw [if_pos rfl, ← hα, daggerInner_smul_left, daggerInner_smul_right, hcup, norm_mul, norm_mul,
    RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hd.le, norm_one] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt hd.le, ← h]
  ring

variable [Fintype V] [Fintype E]

/-- Up to phases the plaquette operators have the same matrix elements between copied labels as
between the labels of whole links. -/
theorem exists_phase : ∃ u : (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) → ℂ,
    (∀ c, ‖u c‖ = 1) ∧ ∀ (p : F) c c',
      plaquetteEntry B p (halvedConfig (halfConfig false c)) (halvedConfig (halfConfig false c')) *
        u c = u c' * plaquetteEntry B p c c' := by
  have hB (e : E) (i : SimpleClass C) : ∃ α : ℂ,
      HEq (B.1 _ (Fin.cast (finrank_vertexWord_halved_inr o first e i).symm 0)) (α • cup i.out) ∧
        ‖α * Real.sqrt (PivotalCategoryB.scalarDim ℂ i.out).re‖ = 1 := by
    obtain ⟨h, h', -, hW⟩ := exists_vertexWord_halved_inr (C := C) o first e fun _ => i
    exact exists_frame_eq_smul_cup B i hW (finrank_vertexWord_halved_inr o first e i) _
  choose α hα hα1 using hB
  let θ (e : E) (i : SimpleClass C) : ℂ := α e i * Real.sqrt (PivotalCategoryB.scalarDim ℂ i.out).re
  have hθ e i : θ e i * starRingEnd ℂ (θ e i) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα1, one_pow, Complex.ofReal_one]
  refine ⟨fun c => ∏ e, starRingEnd ℂ (θ e (c (Sum.inl e)).down), fun c => ?_, fun p c c' => ?_⟩
  · rw [norm_prod]
    exact Finset.prod_eq_one fun e _ => (RCLike.norm_conj _).trans (hα1 _ _)
  by_cases h : LocallyRelated p c c'
  · have cast_heq : ∀ {P Q R : C} (g : P ⟶ Q) (e : Q = R), HEq (g ≫ eqToHom e) g := by
      rintro P Q _ g rfl
      rw [eqToHom_refl, Category.comp_id]
    have hold : ∀ {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} {v : V} (hv : IsStable c v)
        (hv'), HEq (stableVertex B.1 c v hv)
          (stableVertex B.1 (halvedConfig (halfConfig false c)) (Sum.inl v) hv') := fun _ _ =>
      (cast_heq _ _).trans ((FurtherTheory.StringNet.frame_heq_of_val B
        (vertexWord_halved_inl o first _ _).symm _ _ rfl).trans (cast_heq _ _).symm)
    have hmid : ∀ {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} {e : E} (hv'),
        HEq (stableVertex B.1 (halvedConfig (halfConfig false c)) (Sum.inr e) hv')
          (α e (c (Sum.inl e)).down • cup (c (Sum.inl e)).down.out) := by
      intro c e hv'
      have he : Γ.edge (posDart Γ.dual o e) = e := (posDart_spec Γ.dual o e).2
      refine (cast_heq _ _).trans ((hα e (c (Sum.inl (Γ.edge (posDart Γ.dual o e)))).down).trans ?_)
      rw [he]
    rw [plaquetteEntry_of_locallyRelated B h,
      plaquetteEntry_of_locallyRelated B (locallyRelated_halfConfig.2 h)]
    refine (congrArg (· * _) (loopAmplitude_halved (fun e he => congrArg ULift.down (h.1 e he)) _
      (fun v => stableVertex B.1 c v.1 (h.2.2 v.1 v.2).1)
      (fun v => stableVertex B.1 c' v.1 (h.2.2 v.1 v.2).2) _ _ (fun v _ _ => hold _ _)
      (fun v _ _ => hold _ _) (fun e _ => hmid _) fun e _ => hmid _)).trans ?_
    rw [mul_right_comm]
    refine congrArg (· * _) ?_
    rw [Finset.prod_subset (Finset.filter_subset _ _) fun e _ he => ?_, ← Finset.prod_mul_distrib]
    · exact Finset.prod_congr rfl fun e _ => by rw [mul_right_comm, hθ, one_mul]
    · rw [h.1 e fun he' => he (Finset.mem_filter.2 ⟨Finset.mem_univ e, he'⟩)]
      exact hθ _ _
  · rw [plaquetteEntry_eq_zero B h, plaquetteEntry_eq_zero B (mt locallyRelated_halfConfig.1 h),
      zero_mul, mul_zero]

end Phases

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  {D V E F : Type} [Fintype D] [Fintype V] [Fintype E] [Fintype F]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- **Where the halves of every link agree, the Hamiltonian with split links is that with whole
links.** -/
theorem exists_linearIsometry_halfConfig :
    ∃ J : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) →ₗᵢ[ℂ]
        EuclideanSpace ℂ (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s),
      (∀ c, ∃ u : ℂ, ‖u‖ = 1 ∧
        J (EuclideanSpace.single c 1) = EuclideanSpace.single (halfConfig false c) u) ∧
      ∀ ψ, latticeHamiltonian Γ o first B true (J ψ) =
        J (latticeHamiltonian Γ o first B false ψ) := by
  obtain ⟨u, hu, hB⟩ := exists_phase B (Γ := Γ) (o := o) (first := first)
  let A := (hamiltonianMatrix (halved Γ) (halvedOrientation o)
    (halvedFirst o first) B).submatrix halvedConfig halvedConfig
  have hA c c' : A (halfConfig false c') (halfConfig false c) * u c =
      u c' * hamiltonianMatrix Γ o first B c' c := by
    have hc : halvedConfig (halfConfig false c') = halvedConfig (halfConfig false c) ↔ c' = c :=
      halvedConfig_injective.eq_iff.trans halfConfig_injective.eq_iff
    have hs (v : V) : IsStable (halvedConfig (halfConfig false c')) (Sum.inl v) ↔ IsStable c' v :=
      isStable_halvedConfig_inl
    have h1 (a : ℂ) : (if c' = c then a else 0) * u c = u c' * if c' = c then a else 0 := by
      split_ifs with h
      · rw [h, mul_comm]
      · rw [zero_mul, mul_zero]
    simp only [A, hamiltonianMatrix, Matrix.submatrix_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, Matrix.of_apply, hc,
      Fintype.sum_sum_type, hs, isStable_halvedConfig_halfConfig, if_true, sub_self,
      Finset.sum_const_zero, add_zero, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, sub_mul,
      mul_sub, hB, h1]
  have hA' c x (h : A x (halfConfig false c) ≠ 0) : x ∈ Set.range (halfConfig false) := by
    by_contra hx
    have hne : halvedConfig x ≠ halvedConfig (halfConfig false c) := fun h =>
      hx ⟨c, (halvedConfig_injective h).symm⟩
    have hp (p : F) : plaquetteEntry B p (halvedConfig (halfConfig false c)) (halvedConfig x) = 0 :=
      by_contra fun h => hx (exists_halfConfig_eq_of_isStable fun e =>
        (isStable_iff_of_locallyRelated (locallyRelated_of_ne_zero B h) _).2
          (isStable_halvedConfig_halfConfig c e))
    exact h (by simp [A, hamiltonianMatrix, Matrix.sum_apply, hne, hp, -Finset.sum_sub_distrib])
  let L := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ∘ₗ
    Function.ExtendByZero.linearMap ℂ
      (halfConfig (C := C) (Γ := Γ) (o := o) (first := first) false) ∘ₗ
        LinearMap.mulLeft ℂ u ∘ₗ (WithLp.linearEquiv 2 ℂ _).toLinearMap
  have hL (ψ) : (L ψ).ofLp = Function.extend (halfConfig false) (u * ψ.ofLp) 0 := rfl
  refine ⟨⟨L, fun ψ => ?_⟩, fun c => ⟨u c, hu c, PiLp.ext fun x => ?_⟩, fun ψ =>
    PiLp.ext fun x => congrFun ((mulVec_extend_zero halfConfig_injective hA' _).trans
      (congrArg (Function.extend _ · _) (funext fun c' => ?_))) x⟩
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hL]
    refine congrArg Real.sqrt (Fintype.sum_of_injective _ halfConfig_injective _ _
      (fun x hx => ?_) fun c => ?_).symm
    · rw [Function.extend_apply' _ _ _ hx]
      simp
    · rw [halfConfig_injective.extend_apply, Pi.mul_apply, norm_mul, hu, one_mul]
  · change L (EuclideanSpace.single c 1) x = EuclideanSpace.single (halfConfig false c) (u c) x
    rw [hL, PiLp.ofLp_single, PiLp.single_apply]
    by_cases hx : x ∈ Set.range (halfConfig false)
    · obtain ⟨c', rfl⟩ := hx
      rw [halfConfig_injective.extend_apply, Pi.mul_apply, Pi.single_apply, mul_ite, mul_one,
        mul_zero]
      by_cases h : c' = c
      · rw [if_pos h, if_pos (congrArg _ h), h]
      · rw [if_neg h, if_neg (halfConfig_injective.ne h)]
    · rw [Function.extend_apply' _ _ _ hx, if_neg fun h => hx ⟨c, h.symm⟩]
      rfl
  · refine (Finset.sum_congr rfl fun c _ => ?_).trans (Finset.mul_sum _ _ _).symm
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (hA c c')).trans (mul_assoc _ _ _))

end Supplements.LevinWen
