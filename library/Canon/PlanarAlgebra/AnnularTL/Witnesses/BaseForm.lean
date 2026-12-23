import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence

/-!
# The invariant form of a lowest weight module

For a valid invariant the classes of the diagrams from the lowest weight to itself are multiples
of one: a turn by `2j` points is `ω ^ j`, a pair of closed curves is `t`, closed curves are zero
for a shading. This linear form on the space at the lowest weight gives, at every real loop value
`δ`, the pairing `⟨D, D'⟩ = δ ^ c * value (D* ∘ D')` of Jones, `c` being the number of erased
circles. It is used in the tests of the lowest weight modules.

## Main definitions

* `AnnularTL.Witnesses.baseFunctional`: the linear form at the lowest weight.
* `AnnularTL.Witnesses.jonesForm`: the invariant form of a valid invariant.
-/

namespace AnnularTL.Witnesses

open Finsupp

/-- The turn of a rotation is determined by it. -/
theorem rotation_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (Diagram.rotation n) := by
  intro a b h
  have e := congrArg (fun D : Diagram n n => D.arc (Sum.inl (0, ⟨0, hn⟩))) h
  simp only [Diagram.rotation_arc_inl, Sum.inr.injEq] at e
  have := congrArg Point.pos e
  rw [Point.pos_shift, Point.pos_shift] at this
  omega

/-- The reflection of a rotation turns the other way. -/
theorem adjoint_rotation (n : ℕ) (c : ℤ) :
    (Diagram.rotation n c).adjoint = Diagram.rotation n (-c) := by
  refine Diagram.ext (funext fun x => ?_) rfl
  rcases x with x | x <;>
    simp [Diagram.adjoint, Diagram.rotation_arc_inl, Diagram.rotation_arc_inr]

/-- The turn of a shaded rotation is even. -/
theorem exists_turn_eq_two_mul {k : ℕ+} {D : ShadedDiagram (.marked k) (.marked k)} {c : ℤ}
    (h : D.1 = Diagram.rotation _ c) : ∃ j, c = 2 * j := by
  let o : Point (ShadedObj.marked k).size := (0, ⟨0, Nat.mul_pos Nat.two_pos k.pos⟩)
  have hg := D.2.1 o (o.shift c) (by rw [h]; rfl)
  rw [Point.pos_shift, show o.pos = 0 by simp [o, Point.pos]] at hg
  simp [ShadedObj.gapShade] at hg
  exact ⟨c / 2, by omega⟩

/-- The multiple of the radial class that a diagram at the lowest weight is, for an invariant
`(k, ω)`: `ω ^ j` for the turn by `2j` points, zero if some curve returns. -/
noncomputable def rotationValue (ω : ℂ) {n : ℕ} (D : Diagram n n) : ℂ :=
  open Classical in if h : ∃ c : ℤ, D = Diagram.rotation n c then ω ^ (h.choose / 2) else 0

/-- The value of a rotation. -/
theorem rotationValue_rotation (ω : ℂ) {n : ℕ} (hn : 0 < n) (c : ℤ) :
    rotationValue ω (Diagram.rotation n c) = ω ^ (c / 2) := by
  have h : ∃ a : ℤ, Diagram.rotation n c = Diagram.rotation n a := ⟨c, rfl⟩
  rw [rotationValue, dif_pos h, ← rotation_injective hn h.choose_spec]

/-- Turning the inner circle by `2j` further points multiplies the value by `ω ^ j`. -/
theorem rotationValue_shiftInner {ω : ℂ} (hω : ω ≠ 0) {n : ℕ} (hn : 0 < n) (D : Diagram n n)
    (j : ℤ) : rotationValue ω (D.shiftInner (2 * j)) = ω ^ j * rotationValue ω D := by
  by_cases h : ∃ c : ℤ, D = Diagram.rotation n c
  · obtain ⟨c, rfl⟩ := h
    rw [Diagram.rotation, Diagram.shiftInner_shiftInner]
    show rotationValue ω (Diagram.rotation n _) = _ * rotationValue ω (Diagram.rotation n c)
    rw [rotationValue_rotation ω hn, rotationValue_rotation ω hn, ← zpow_add₀ hω]
    congr 1
    omega
  · have h' : ¬ ∃ c : ℤ, D.shiftInner (2 * j) = Diagram.rotation n c := fun ⟨c, hc⟩ =>
      h ⟨c + -(2 * j), by
        have := congrArg (Diagram.shiftInner (-(2 * j))) hc
        rw [Diagram.rotation, Diagram.shiftInner_shiftInner, Diagram.shiftInner_shiftInner,
          add_neg_cancel, Diagram.shiftInner_zero] at this
        exact this⟩
    rw [rotationValue, dif_neg h', rotationValue, dif_neg h, mul_zero]

/-- The multiple of the radial class that a diagram at the lowest weight is. -/
noncomputable def baseValue : (inv : Invariant) → ShadedDiagram inv.base inv.base → ℂ
  | .rotation _ ω, D => rotationValue ω D.1
  | .loop t, D => (t : ℂ) ^ (D.1.loops / 2)
  | .shading _, D => if D.1.loops = 0 then 1 else 0

/-- An eigenvalue of a valid invariant is not zero. -/
theorem ne_zero_of_isValid {k : ℕ+} {ω : ℂ} (hv : (Invariant.rotation k ω).IsValid) : ω ≠ 0 := by
  have h : ω ^ (k : ℕ) = 1 := hv
  rintro rfl
  simp [zero_pow k.pos.ne'] at h

/-- The radial diagram has value one. -/
theorem baseValue_id (inv : Invariant) :
    baseValue inv ⟨Diagram.id _, Diagram.isShaded_id _⟩ = 1 := by
  cases inv with
  | rotation k ω =>
    show rotationValue ω (Diagram.id _) = 1
    have hn : 0 < (ShadedObj.marked k).size := Nat.mul_pos Nat.two_pos k.pos
    rw [← Diagram.rotation_zero]
    exact (rotationValue_rotation ω hn 0).trans (by simp)
  | loop t => simp [baseValue, Diagram.id]
  | shading s => simp [baseValue, Diagram.id]

/-- The values of a valid invariant respect the relations. -/
theorem relations_le_ker_baseValue (inv : Invariant) (hv : inv.IsValid) :
    inv.relations inv.base ≤ LinearMap.ker (linearCombination ℂ (baseValue inv)) := by
  have hdiff : ∀ (D D' : ShadedDiagram inv.base inv.base) (c : ℂ),
      baseValue inv D' = c * baseValue inv D →
        single D' 1 - c • single D 1 ∈ LinearMap.ker (linearCombination ℂ (baseValue inv)) :=
    fun D D' c h => by simp [h]
  have hloose : (∀ D D' : ShadedDiagram inv.base inv.base, D.1.LooselyEquivalent D'.1 →
      baseValue inv D' = baseValue inv D) →
      ∀ D D', D.1.LooselyEquivalent D'.1 →
        single D' 1 - single D 1 ∈ LinearMap.ker (linearCombination ℂ (baseValue inv)) :=
    fun h D D' e => by simpa using hdiff D D' 1 (by rw [one_mul]; exact h D D' e)
  cases inv with
  | rotation k ω =>
    have hn : 0 < (ShadedObj.marked k).size := Nat.mul_pos Nat.two_pos k.pos
    have hω := ne_zero_of_isValid hv
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · refine hloose (fun D D' ⟨c, hc⟩ => ?_) D D' h
      show rotationValue ω D'.1 = rotationValue ω D.1
      rw [← hc, Diagram.twist]
      have e : c * ((ShadedObj.marked k).size : ℤ) = 2 * ((k : ℕ) * c) := by
        simp [ShadedObj.size, ShadedObj.weight]; ring
      refine (congrArg (fun a => rotationValue ω (D.1.shiftInner a)) e).trans ?_
      refine (rotationValue_shiftInner hω hn D.1 _).trans ?_
      have h1 : ω ^ (k : ℕ) = 1 := hv
      rw [zpow_mul, zpow_natCast, h1, one_zpow, one_mul]
      rfl
    · have hD : baseValue (.rotation k ω) D = 0 := by
        show rotationValue ω D.1 = 0
        refine dif_neg fun ⟨c, hc⟩ => h.ne ?_
        show D.1.throughCount = (ShadedObj.marked k).size
        rw [hc]
        exact (Diagram.throughCount_eq_iff _).2 fun _ => rfl
      exact LinearMap.mem_ker.2
        ((linearCombination_single ℂ (1 : ℂ) D).trans (by rw [hD, smul_zero]))
    · refine hdiff D D' ω ?_
      show rotationValue ω D'.1 = ω * rotationValue ω D.1
      rw [h]
      refine (congrArg (rotationValue ω) (Diagram.comp_rotation D.1 2).1).trans ?_
      have := rotationValue_shiftInner hω hn D.1 1
      rwa [mul_one, zpow_one] at this
  | loop t =>
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · refine hloose (fun D D' ⟨c, hc⟩ => ?_) D D' h
      simp only [baseValue, ← hc]
      rfl
    · refine hdiff D D' t ?_
      have e : D'.1.loops = 2 + D.1.loops := by rw [h]; exact (Diagram.comp_concentric D.1 2).2.1
      simp only [baseValue, e]
      rw [show (2 + D.1.loops) / 2 = D.1.loops / 2 + 1 by omega, pow_succ']
  | shading s =>
    refine Submodule.span_le.2 ?_
    rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩)
    · refine hloose (fun D D' ⟨c, hc⟩ => ?_) D D' h
      simp only [baseValue, ← hc]
      rfl
    · have hD : baseValue (.shading s) D = 0 := if_neg h
      exact LinearMap.mem_ker.2
        ((linearCombination_single ℂ (1 : ℂ) D).trans (by rw [hD, smul_zero]))

/-- The linear form on the space of a valid invariant at its lowest weight. -/
noncomputable def baseFunctional (inv : Invariant) (hv : inv.IsValid) :
    inv.LowestWeightModule inv.base →ₗ[ℂ] ℂ :=
  (inv.relations inv.base).liftQ _ (relations_le_ker_baseValue inv hv)

/-- The linear form on a class. -/
theorem baseFunctional_classOf (inv : Invariant) (hv : inv.IsValid)
    (D : ShadedDiagram inv.base inv.base) :
    baseFunctional inv hv (inv.classOf D) = baseValue inv D :=
  (Submodule.liftQ_apply _ _ _).trans
    ((linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))

/-- Reflection conjugates the values. -/
theorem baseValue_adjoint (inv : Invariant) (hv : inv.IsValid)
    (D D' : ShadedDiagram inv.base inv.base) (h : D'.1 = D.1.adjoint) :
    baseValue inv D' = starRingEnd ℂ (baseValue inv D) := by
  cases inv with
  | rotation k ω =>
    have hn : 0 < (ShadedObj.marked k).size := Nat.mul_pos Nat.two_pos k.pos
    have h1 : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hv k.pos.ne'
    show rotationValue ω D'.1 = starRingEnd ℂ (rotationValue ω D.1)
    by_cases hD : ∃ c : ℤ, D.1 = Diagram.rotation _ c
    · obtain ⟨c, hc⟩ := hD
      obtain ⟨j, rfl⟩ := exists_turn_eq_two_mul (k := k) hc
      have hc' : D'.1 = Diagram.rotation _ (-(2 * j)) :=
        h.trans ((congrArg Diagram.adjoint hc).trans (adjoint_rotation _ _))
      rw [hc', hc]
      refine (rotationValue_rotation ω hn _).trans ?_
      refine Eq.trans ?_ (congrArg (starRingEnd ℂ) (rotationValue_rotation ω hn (2 * j))).symm
      rw [show -(2 * j) / 2 = -j by omega, show 2 * j / 2 = j by omega, map_zpow₀,
        ← Complex.inv_eq_conj h1, inv_zpow']
    · have hD' : ¬ ∃ c : ℤ, D'.1 = Diagram.rotation _ c := fun ⟨c, hc⟩ => hD ⟨-c, by
        have := congrArg Diagram.adjoint (h.symm.trans hc)
        rwa [adjoint_rotation, Diagram.adjoint_adjoint] at this⟩
      rw [rotationValue, dif_neg hD', rotationValue, dif_neg hD, map_zero]
  | loop t => simp [baseValue, h, Diagram.adjoint]
  | shading s =>
    simp only [baseValue, h, Diagram.adjoint]
    split_ifs <;> simp

variable (inv : Invariant) (hv : inv.IsValid) (δ : ℝ)

/-- The pairing of two diagrams from the lowest weight to the same object. -/
noncomputable def pairing {x : ShadedObj} (D : ShadedDiagram inv.base x) :
    inv.LowestWeightModule x →ₗ[ℂ] ℂ :=
  baseFunctional inv hv ∘ₗ inv.act δ ⟨D.1.adjoint, D.2.adjoint⟩

/-- The pairing with a class. -/
theorem pairing_classOf {x : ShadedObj} (D D' : ShadedDiagram inv.base x) :
    pairing inv hv δ D (inv.classOf D') = (δ : ℂ) ^ D.1.adjoint.circles D'.1 *
      baseValue inv ⟨D.1.adjoint.comp D'.1, D.2.adjoint.comp D'.2⟩ := by
  rw [pairing, LinearMap.comp_apply, Invariant.act_classOf, map_smul, baseFunctional_classOf]
  rfl

/-- The pairing is Hermitian. -/
theorem pairing_conj {x : ShadedObj} (D D' : ShadedDiagram inv.base x) :
    starRingEnd ℂ (pairing inv hv δ D (inv.classOf D')) =
      pairing inv hv δ D' (inv.classOf D) := by
  rw [pairing_classOf, pairing_classOf, map_mul, map_pow, Complex.conj_ofReal,
    ← baseValue_adjoint inv hv _ ⟨D'.1.adjoint.comp D.1, D'.2.adjoint.comp D.2⟩ (by
      rw [Diagram.adjoint_comp, Diagram.adjoint_adjoint])]
  congr 2
  have := Diagram.circles_adjoint D.1.adjoint D'.1
  rwa [Diagram.adjoint_adjoint, eq_comm] at this

/-- The form on combinations of diagrams, conjugate linear in the first. -/
noncomputable def preForm (x : ShadedObj) :
    (ShadedDiagram inv.base x →₀ ℂ) →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ where
  toFun m := m.sum fun D a => starRingEnd ℂ a • pairing inv hv δ D
  map_add' m m' := sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [map_add, add_smul]
  map_smul' c m := by
    rw [sum_smul_index fun _ => by simp, smul_sum]
    exact sum_congr fun D _ => by rw [map_mul, smul_smul]

/-- The form on a multiple of a diagram. -/
theorem preForm_single (x : ShadedObj) (D : ShadedDiagram inv.base x) (a : ℂ) :
    preForm inv hv δ x (single D a) = starRingEnd ℂ a • pairing inv hv δ D := by
  show (single D a).sum (fun D a => starRingEnd ℂ a • pairing inv hv δ D) = _
  exact sum_single_index (by simp)

/-- The relations are null on the left too, the form being Hermitian. -/
theorem relations_le_ker_preForm (x : ShadedObj) :
    inv.relations x ≤ LinearMap.ker (preForm inv hv δ x) := by
  intro m hm
  have key : ∀ (m : ShadedDiagram inv.base x →₀ ℂ) (D' : ShadedDiagram inv.base x),
      preForm inv hv δ x m (inv.classOf D') =
        starRingEnd ℂ (pairing inv hv δ D' (Submodule.Quotient.mk m)) := by
    intro m D'
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [hf, hg]
    | single D a =>
      rw [preForm_single, LinearMap.smul_apply, smul_eq_mul, ← pairing_conj, ← map_mul,
        ← smul_eq_mul, ← map_smul]
      congr 2
      show a • (inv.relations x).mkQ (single D 1) = _
      rw [← map_smul, smul_single_one]
      rfl
  refine LinearMap.mem_ker.2 (LinearMap.ext fun w => ?_)
  induction w using Submodule.Quotient.induction_on with
  | _ n =>
    induction n using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [LinearMap.zero_apply] at hf hg ⊢
      rw [Submodule.Quotient.mk_add, map_add, hf, hg, add_zero]
    | single D' a =>
      have e : (Submodule.Quotient.mk (single D' a) : inv.LowestWeightModule x) =
          a • inv.classOf D' := by
        show _ = a • (inv.relations x).mkQ (single D' 1)
        rw [← map_smul, smul_single_one]
        rfl
      rw [e, map_smul, key, (Submodule.Quotient.mk_eq_zero _).2 hm]
      simp

/-- Jones's invariant form on the lowest weight module of a valid invariant. -/
noncomputable def jonesForm (x : ShadedObj) :
    inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ :=
  (inv.relations x).liftQ (preForm inv hv δ x) (relations_le_ker_preForm inv hv δ x)

/-- The form on two classes is `δ` to the number of circles erased in `D* ∘ D'` times the value
of that diagram. -/
theorem jonesForm_classOf {x : ShadedObj} (D D' : ShadedDiagram inv.base x) :
    jonesForm inv hv δ x (inv.classOf D) (inv.classOf D') = (δ : ℂ) ^ D.1.adjoint.circles D'.1 *
      baseValue inv ⟨D.1.adjoint.comp D'.1, D.2.adjoint.comp D'.2⟩ := by
  rw [← pairing_classOf]
  show (inv.relations x).liftQ (preForm inv hv δ x) _ (Submodule.Quotient.mk (single D 1)) _ = _
  rw [Submodule.liftQ_apply, preForm_single, map_one, one_smul]

/-- The form is invariant. -/
theorem isAdjointForm_jonesForm : inv.IsInvariantForm δ (jonesForm inv hv δ) := by
  intro x y T D D' TD T'D' hTD hT'D'
  obtain rfl : TD = ⟨T.1.comp D.1, T.2.comp D.2⟩ := Subtype.ext hTD
  obtain rfl : T'D' = ⟨T.1.adjoint.comp D'.1, T.2.adjoint.comp D'.2⟩ := Subtype.ext hT'D'
  rw [jonesForm_classOf, jonesForm_classOf, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
  refine congrArg₂ (· * ·) (congrArg ((δ : ℂ) ^ ·) ?_) (congrArg (baseValue inv) (Subtype.ext ?_))
  · show T.1.circles D.1 + (T.1.comp D.1).adjoint.circles D'.1 =
      T.1.adjoint.circles D'.1 + D.1.adjoint.circles (T.1.adjoint.comp D'.1)
    rw [Diagram.circles_assoc, Diagram.circles_adjoint, Diagram.adjoint_comp]
  · show (T.1.comp D.1).adjoint.comp D'.1 = D.1.adjoint.comp (T.1.adjoint.comp D'.1)
    rw [Diagram.adjoint_comp, Diagram.comp_assoc]

/-- The form takes the value one on the generator. -/
theorem jonesForm_radial :
    jonesForm inv hv δ inv.base (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩)
      (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) = 1 := by
  rw [jonesForm_classOf]
  simp only [Diagram.adjoint_id, Diagram.circles_id_left, pow_zero, one_mul]
  exact (congrArg (baseValue inv) (Subtype.ext (Diagram.id_comp _))).trans (baseValue_id inv)

end AnnularTL.Witnesses
