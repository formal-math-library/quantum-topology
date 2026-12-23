import Canon.RingTheory.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.RingTheory.TwoSidedIdeal.Lattice


namespace Ring

theorem isTwoSided_span_center {R : Type*} [Ring R] (m : Ideal (Subring.center R)) :
    (Ideal.span (Subtype.val '' (m : Set (Subring.center R)))).IsTwoSided := by
  refine ⟨fun {a} b ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rw [← Subring.mem_center_iff.mp c.2 b]
    exact Ideal.mul_mem_left _ b (Submodule.subset_span ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx

theorem coe_span_center_due (R : Type*) [Ring R] (m : Ideal (Subring.center R)) :
    (TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R))) : Set R) =
      Ideal.span (Subtype.val '' (m : Set (Subring.center R))) := by
  have := isTwoSided_span_center m
  set J := Ideal.span (Subtype.val '' (m : Set (Subring.center R)))
  apply le_antisymm
  · have h : TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R))) ≤ J.toTwoSided :=
      TwoSidedIdeal.span_le.mpr (by rw [Ideal.coe_toTwoSided]; exact Submodule.subset_span)
    intro x hx
    have hx' : x ∈ J.toTwoSided := h hx
    exact Ideal.mem_toTwoSided.mp hx'
  · have h : J ≤ (TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R)))).asIdeal :=
      Ideal.span_le.mpr (by rw [TwoSidedIdeal.coe_asIdeal]; exact TwoSidedIdeal.subset_span)
    intro x hx
    exact TwoSidedIdeal.mem_asIdeal.mp (h hx)

theorem mem_span_center_iff_due {R : Type*} [Ring R] (m : Ideal (Subring.center R)) (x : R) :
    x ∈ TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R))) ↔
      x ∈ m • (⊤ : Submodule (Subring.center R) R) := by
  rw [← SetLike.mem_coe, coe_span_center_due, SetLike.mem_coe]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc, rfl⟩ := hy
      have h1 : (c : R) = c • (1 : R) := by rw [Subring.smul_def, smul_eq_mul, mul_one]
      rw [h1]
      exact Submodule.smul_mem_smul hc trivial
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      rw [smul_eq_mul]
      refine Submodule.smul_induction_on (p := fun y => r * y ∈ _) hy ?_ ?_
      · intro c hc z _
        have h2 : r * (c • z) = c • (r * z) := by
          simp only [Subring.smul_def, smul_eq_mul]
          rw [← mul_assoc, Subring.mem_center_iff.mp c.2 r, mul_assoc]
        rw [h2]
        exact Submodule.smul_mem_smul hc trivial
      · intro y z hy hz
        rw [mul_add]
        exact Submodule.add_mem _ hy hz
  · intro hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro c hc z _
      have h3 : c • z = z * (c : R) := by
        rw [Subring.smul_def, smul_eq_mul, Subring.mem_center_iff.mp c.2 z]
      rw [h3]
      exact Ideal.mul_mem_left _ z (Submodule.subset_span ⟨c, hc, rfl⟩)
    · intro y z hy hz
      exact Ideal.add_mem _ hy hz

theorem freeAlgebra_lift_eq_sum {X A : Type*} [Ring A] (r : X → A) (f : FreeAlgebra ℤ X) :
    FreeAlgebra.lift ℤ r f = (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.sum
      fun v c => c • FreeMonoid.lift r v := by
  have h : FreeAlgebra.lift ℤ r = (MonoidAlgebra.lift ℤ A (FreeMonoid X) (FreeMonoid.lift r)).comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X)).toAlgHom := by
    ext x
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h, AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  rfl

theorem matrix_two_not_identity_of_lt_four {d : ℕ} (hd : d < 4) (f : FreeAlgebra ℤ (Fin d))
    (hml : FreeAlgebra.IsMultilinear f) (hmon : FreeAlgebra.Monic f) :
    ¬ FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) f := by
  classical
  intro hpi
  obtain ⟨w, hwu, -⟩ := hmon
  set g := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff with hg
  have hwmem : w ∈ g.support := Finsupp.mem_support_iff.mpr hwu.ne_zero
  have hperm : ∀ v ∈ g.support, v.toList.Perm (List.finRange d) := by
    intro v hv
    refine List.perm_iff_count.mpr fun a => ?_
    rw [hml a v hv, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange a)]
  have h0 : ∀ l : List (Fin 0), l.Perm (List.finRange 0) → l = [] := by
    intro l hl
    exact List.eq_nil_of_length_eq_zero (hl.length_eq.trans (List.length_finRange))
  have h1 : ∀ l : List (Fin 1), l.Perm (List.finRange 1) → l = [0] := by
    intro l hl
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hl.length_eq.trans (List.length_finRange))
    rw [Subsingleton.elim a 0]
  have h2 : ∀ l : List (Fin 2), l.Perm (List.finRange 2) → l = [0, 1] ∨ l = [1, 0] := by
    intro l hl
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hl.length_eq.trans (List.length_finRange))
    have e : List.finRange 2 = [0, 1] := by decide
    rw [e] at hl
    revert hl
    revert a b
    decide
  have h3 : ∀ l : List (Fin 3), l.Perm (List.finRange 3) → l = [0, 1, 2] ∨ l = [0, 2, 1] ∨
      l = [1, 0, 2] ∨ l = [1, 2, 0] ∨ l = [2, 0, 1] ∨ l = [2, 1, 0] := by
    intro l hl
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp (hl.length_eq.trans (List.length_finRange))
    have e : List.finRange 3 = [0, 1, 2] := by decide
    rw [e] at hl
    revert hl
    revert a b c
    decide
  let st : ℕ → Matrix (Fin 2) (Fin 2) ℚ := fun k =>
    if k = 0 then !![1, 0; 0, 0] else if k = 1 then !![0, 1; 0, 0] else !![0, 0; 0, 1]
  let r : Fin d → Matrix (Fin 2) (Fin 2) ℚ := fun i => st (w.toList.idxOf i)
  have hw := hperm w hwmem
  have key : ∀ v ∈ g.support,
      FreeMonoid.lift r v = if v = w then FreeMonoid.lift r w else 0 := by
    intro v hv
    have hv' := hperm v hv
    rw [← FreeMonoid.toList.apply_eq_iff_eq, FreeMonoid.lift_apply, FreeMonoid.lift_apply]
    simp only [r]
    interval_cases d
    · rw [h0 _ hv', h0 _ hw]
      simp
    · rw [h1 _ hv', h1 _ hw]
      simp
    · rcases h2 _ hv' with h | h <;> rcases h2 _ hw with h' | h' <;>
        simp [h, h', st] <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp)
    · rcases h3 _ hv' with h | h | h | h | h | h <;>
        rcases h3 _ hw with h' | h' | h' | h' | h' | h' <;>
        simp [h, h', st] <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hne : FreeMonoid.lift r w ≠ 0 := by
    rw [FreeMonoid.lift_apply]
    simp only [r]
    interval_cases d
    · rw [h0 _ hw]
      simp
    · rw [h1 _ hw]
      simp [st, ← Matrix.ext_iff]
    · rcases h2 _ hw with h' | h' <;> simp [h', st, ← Matrix.ext_iff]
    · rcases h3 _ hw with h' | h' | h' | h' | h' | h' <;>
        simp [h', st, ← Matrix.ext_iff]
  have hmem : _ ∈ FreeAlgebra.evalSet (Matrix (Fin 2) (Fin 2) ℚ) f := ⟨r, rfl⟩
  rw [FreeAlgebra.IsPolynomialIdentity] at hpi
  rw [hpi, Set.mem_singleton_iff] at hmem
  beta_reduce at hmem
  rw [freeAlgebra_lift_eq_sum, ← hg, Finsupp.sum,
    Finset.sum_eq_single w (fun v hv hvw => by rw [key v hv, if_neg hvw, smul_zero])
      (fun h => absurd hwmem h)] at hmem
  rcases Int.isUnit_iff.mp hwu with h | h
  · rw [h, one_smul] at hmem
    exact hne hmem
  · rw [h, neg_one_smul, neg_eq_zero] at hmem
    exact hne hmem

theorem matrix_two_standard_four (a b c d : Matrix (Fin 2) (Fin 2) ℚ) :
    (a * b - b * a) * (c * d - d * c) + (c * d - d * c) * (a * b - b * a) -
        ((a * c - c * a) * (b * d - d * b) + (b * d - d * b) * (a * c - c * a)) +
      ((a * d - d * a) * (b * c - c * b) + (b * c - c * b) * (a * d - d * a)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem matrix_two_exists_identity_four :
    ∃ f : FreeAlgebra ℤ (Fin 4), FreeAlgebra.IsMultilinear f ∧ FreeAlgebra.Monic f ∧
      FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) f := by
  set x : Fin 4 → FreeAlgebra ℤ (Fin 4) := FreeAlgebra.ι ℤ with hx
  set f : FreeAlgebra ℤ (Fin 4) :=
    (x 0 * x 1 - x 1 * x 0) * (x 2 * x 3 - x 3 * x 2) +
        (x 2 * x 3 - x 3 * x 2) * (x 0 * x 1 - x 1 * x 0) -
      ((x 0 * x 2 - x 2 * x 0) * (x 1 * x 3 - x 3 * x 1) +
        (x 1 * x 3 - x 3 * x 1) * (x 0 * x 2 - x 2 * x 0)) +
      ((x 0 * x 3 - x 3 * x 0) * (x 1 * x 2 - x 2 * x 1) +
        (x 1 * x 2 - x 2 * x 1) * (x 0 * x 3 - x 3 * x 0)) with hf
  obtain ⟨P, hP⟩ : ∃ P : List (Fin 4) → FreeAlgebra ℤ (Fin 4) → Prop, P = fun S p =>
      ∀ v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid p).coeff.support, v.toList.Perm S :=
    ⟨_, rfl⟩
  have hadd : ∀ S p q, P S p → P S q → P S (p + q) := by
    classical
    subst hP
    intro S p q hp hq v hv
    rw [map_add, MonoidAlgebra.coeff_add] at hv
    exact (Finset.mem_union.mp (Finsupp.support_add hv)).elim (hp v) (hq v)
  have hsub : ∀ S p q, P S p → P S q → P S (p - q) := by
    classical
    subst hP
    intro S p q hp hq v hv
    rw [map_sub, MonoidAlgebra.coeff_sub] at hv
    exact (Finset.mem_union.mp (Finsupp.support_sub hv)).elim (hp v) (hq v)
  have hmul : ∀ S T p q, P S p → P T q → P (S ++ T) (p * q) := by
    classical
    subst hP
    intro S T p q hp hq v hv
    rw [map_mul] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hv)
    rw [FreeMonoid.toList_mul]
    exact (hp a ha).append (hq b hb)
  have hperm : ∀ S S' p, S.Perm S' → P S p → P S' p := by
    subst hP
    intro S S' p h hp v hv
    exact (hp v hv).trans h
  have hxi : ∀ i, P [i] (x i) := by
    subst hP
    intro i v hv
    have hE : FreeAlgebra.equivMonoidAlgebraFreeMonoid (x i) =
        MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) := by
      simp [hx, FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
    rw [hE, MonoidAlgebra.coeff_single] at hv
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hv), FreeMonoid.toList_of]
  have hC : ∀ a b, P [a, b] (x a * x b - x b * x a) := fun a b =>
    hsub _ _ _ (hmul _ _ _ _ (hxi a) (hxi b))
      (hperm _ _ _ (List.Perm.swap a b []) (hmul _ _ _ _ (hxi b) (hxi a)))
  have hJ : ∀ a b c d, P [a, b, c, d] ((x a * x b - x b * x a) * (x c * x d - x d * x c) +
      (x c * x d - x d * x c) * (x a * x b - x b * x a)) := fun a b c d =>
    hadd _ _ _ (hmul _ _ _ _ (hC a b) (hC c d))
      (hperm _ _ _ List.perm_append_comm (hmul _ _ _ _ (hC c d) (hC a b)))
  have hPf : P [0, 1, 2, 3] f :=
    hadd _ _ _ (hsub _ _ _ (hJ 0 1 2 3) (hperm _ _ _ (by decide) (hJ 0 2 1 3)))
      (hperm _ _ _ (by decide) (hJ 0 3 1 2))
  subst hP
  have hE : ∀ i, FreeAlgebra.equivMonoidAlgebraFreeMonoid (x i) =
      MonoidAlgebra.single (FreeMonoid.of i) (1 : ℤ) := by
    intro i
    simp [hx, FreeAlgebra.equivMonoidAlgebraFreeMonoid, MonoidAlgebra.of_apply]
  refine ⟨f, fun i v hv => ?_, ?_, ?_⟩
  · rw [(hPf v hv).count_eq]
    revert i
    decide
  · refine ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 2 * FreeMonoid.of 3), ?_,
      fun v hv => ?_⟩
    · have h1 : (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff
          (FreeMonoid.of 0 * FreeMonoid.of 1 * (FreeMonoid.of 2 * FreeMonoid.of 3)) = 1 := by
        let _ : DecidableEq (FreeMonoid (Fin 4)) := inferInstanceAs (DecidableEq (List (Fin 4)))
        simp only [hf, map_add, map_sub, map_mul, hE, mul_sub, sub_mul,
          MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_add,
          MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single, Finsupp.add_apply,
          Finsupp.sub_apply, Finsupp.single_apply]
        decide
      rw [h1]
      exact isUnit_one
    · exact (hPf v hv).length_eq.le
  · have hzero : ∀ r : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ, FreeAlgebra.lift ℤ r f = 0 := by
      intro r
      simp only [hf, hx, map_add, map_sub, map_mul, FreeAlgebra.lift_ι_apply]
      exact matrix_two_standard_four (r 0) (r 1) (r 2) (r 3)
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact hzero r
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨0, hzero 0⟩

theorem piDegree_matrix_two_due : Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  have h4 : 4 ∈ {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
      FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) f} :=
    matrix_two_exists_identity_four
  have hinf : sInf {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
      FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) f} = 4 :=
    le_antisymm (Nat.sInf_le h4) (le_csInf ⟨4, h4⟩ fun d ⟨f, hml, hmon, hpi⟩ =>
      not_lt.mp fun hd => matrix_two_not_identity_of_lt_four hd f hml hmon hpi)
  unfold Ring.piDegree
  rw [hinf]

theorem isPolynomialIdentity_iff_forall {R X : Type*} [Ring R] (f : FreeAlgebra ℤ X) :
    FreeAlgebra.IsPolynomialIdentity R f ↔ ∀ r : X → R, FreeAlgebra.lift ℤ r f = 0 := by
  unfold FreeAlgebra.IsPolynomialIdentity FreeAlgebra.evalSet
  constructor
  · intro h r
    have hr : FreeAlgebra.lift ℤ r f ∈ Set.range fun r : X → R => FreeAlgebra.lift ℤ r f :=
      ⟨r, rfl⟩
    rw [h] at hr
    exact hr
  · intro h
    ext y
    constructor
    · rintro ⟨r, rfl⟩
      exact h r
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨0, h 0⟩

theorem isPolynomialIdentity_iff_of_ringEquiv {R S X : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (f : FreeAlgebra ℤ X) :
    FreeAlgebra.IsPolynomialIdentity R f ↔ FreeAlgebra.IsPolynomialIdentity S f := by
  rw [isPolynomialIdentity_iff_forall, isPolynomialIdentity_iff_forall]
  have key : ∀ r : X → R, FreeAlgebra.lift ℤ (e ∘ r) f = e (FreeAlgebra.lift ℤ r f) := by
    intro r
    have h : FreeAlgebra.lift ℤ (e ∘ r) =
        ((e : R →+* S).toIntAlgHom).comp (FreeAlgebra.lift ℤ r) :=
      FreeAlgebra.hom_ext (by ext; simp)
    rw [h]
    rfl
  constructor
  · intro h r
    have hr : e ∘ (e.symm ∘ r) = r := funext fun i => e.apply_symm_apply (r i)
    rw [← hr, key, h, map_zero]
  · intro h r
    exact (map_eq_zero_iff e e.injective).mp (by rw [← key, h])

theorem piDegree_eq_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    Ring.piDegree R = Ring.piDegree S := by
  unfold Ring.piDegree
  congr 2
  ext d
  exact exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
    isPolynomialIdentity_iff_of_ringEquiv e f

theorem isAzumayaOfRankSq_matrix_two_due : Ring.IsAzumayaOfRankSq (Matrix (Fin 2) (Fin 2) ℚ) 2 := by
  let φ : ℚ →+* Subring.center (Matrix (Fin 2) (Fin 2) ℚ) :=
    (Matrix.scalar (Fin 2) : ℚ →+* Matrix (Fin 2) (Fin 2) ℚ).codRestrict _ fun q =>
      Subring.mem_center_iff.mpr fun g =>
        ((Matrix.scalar_commute q (fun r' => Commute.all q r') g).symm).eq
  have hsurj : Function.Surjective φ := by
    intro c
    have hc : (c : Matrix (Fin 2) (Fin 2) ℚ) ∈ Set.center (Matrix (Fin 2) (Fin 2) ℚ) := c.2
    rw [Matrix.center_eq_scalar_image] at hc
    obtain ⟨q, -, hq⟩ := hc
    exact ⟨q, Subtype.ext hq⟩
  let ψ : ℚ ≃+* Subring.center (Matrix (Fin 2) (Fin 2) ℚ) :=
    RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  refine ⟨?_, ?_⟩
  · let e : Matrix (Fin 2) (Fin 2) ℚ ≃+*
        Matrix (Fin 2) (Fin 2) (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) := ψ.mapMatrix
    let e' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[Subring.center (Matrix (Fin 2) (Fin 2) ℚ)]
        Matrix (Fin 2) (Fin 2) (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) :=
      AlgEquiv.ofRingEquiv (f := e) fun x => by
        obtain ⟨q, rfl⟩ := ψ.surjective x
        show (Matrix.scalar (Fin 2) q).map ψ = _
        rw [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Matrix.diagonal_map (map_zero ψ)]
        rfl
    have := _root_.IsAzumaya.matrix (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Fin 2)
    exact _root_.IsAzumaya.of_AlgEquiv _ _ _ e'.symm
  · intro m hm
    have hm0 : ∀ c ∈ m, c = 0 := by
      intro c hc
      by_contra h0
      obtain ⟨q, rfl⟩ := ψ.surjective c
      have hq : q ≠ 0 := fun h => h0 (by rw [h, map_zero])
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hc ((isUnit_iff_ne_zero.mpr hq).map ψ))
    set I := TwoSidedIdeal.span
      (Subtype.val '' (m : Set (Subring.center (Matrix (Fin 2) (Fin 2) ℚ))))
    have hI : I ≤ ⊥ := by
      refine TwoSidedIdeal.span_le.mpr ?_
      rintro _ ⟨c, hc, rfl⟩
      rw [hm0 c hc]
      simp
    have hbij : Function.Bijective (RingCon.mk' I.ringCon) := by
      refine ⟨fun a b hab => ?_, fun y => ?_⟩
      · have hr : I.ringCon a b := (RingCon.eq _).mp hab
        rw [TwoSidedIdeal.rel_iff] at hr
        have h0 : a - b = 0 := by simpa using hI hr
        exact sub_eq_zero.mp h0
      · induction y using Quotient.inductionOn' with
        | h a => exact ⟨a, rfl⟩
    rw [← piDegree_eq_of_ringEquiv (RingEquiv.ofBijective _ hbij), piDegree_matrix_two_due]

end Ring
