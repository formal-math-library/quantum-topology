import Canon.RepresentationTheory.Categorification.KLR.Categorification

noncomputable section

open CategoryTheory QuiverHecke TensorProduct SimpleGraph

universe u v

namespace KLR.Categorification.Sanity

section OneStrand

variable {I : Type u} (G : SimpleGraph I) (k : Type u) [Field k] [DecidableEq I] (i : I)

omit [DecidableEq I] in
/-- `Seq(i) = {(i)}`. -/
theorem mem_seq_single (j : Fin (Finsupp.single i 1).degree → I) :
    j ∈ KLR.seq _ (Finsupp.single i 1) ↔ j = fun _ => i := by
  show Finset.univ.val.map j = _ ↔ _
  rw [Finsupp.toMultiset_single, one_nsmul]
  constructor
  · intro h
    funext a
    have : j a ∈ Finset.univ.val.map j := Multiset.mem_map_of_mem _ (Finset.mem_univ_val a)
    rw [h] at this
    exact Multiset.mem_singleton.1 this
  · rintro rfl
    rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Finsupp.degree_single, Multiset.replicate_one]

/-- `R(i) → k`: `1_{(i)} ↦ 1`, the other idempotents and the dot `↦ 0`. -/
def phi : G.KlrHull k (Finsupp.single i 1).degree →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => match g with
      | .idem j => if j = (fun _ => i) then 1 else 0
      | .dot _ _ => 0
      | .cross _ _ => 0, by
    rintro x y (h | ⟨h, -⟩)
    · cases h with
      | idem j j' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp_all [FreeAlgebra.lift_ι_apply]
      | cross c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | quad c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | far c _ _ _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | braid c _ _ _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | mixed c _ _ => exact absurd c.2 (by simp [Finsupp.degree_single])
      | _ => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero, zero_mul]
    · exact absurd h (Set.notMem_empty _)⟩

/-- `phi(1_j) = [j = (i)]`. -/
theorem phi_idem (j : Fin (Finsupp.single i 1).degree → I) :
    phi G k i (Hull.gen _ _ ∅ (.idem j)) = if j = (fun _ => i) then 1 else 0 := by
  simp only [Hull.gen, phi, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `phi` kills the dot. -/
theorem phi_dot (a : Fin (Finsupp.single i 1).degree) (j : Fin (Finsupp.single i 1).degree → I) :
    phi G k i (Hull.gen _ _ ∅ (.dot a j)) = 0 := by
  simp only [Hull.gen, phi, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `phi(1_ν) = 1`. -/
theorem phi_klrUnit : phi G k i (G.klrUnit k (Finsupp.single i 1)) = 1 := by
  have hs : KLR.seq (Finsupp.single i 1).degree (Finsupp.single i 1) = {fun _ => i} :=
    Set.ext fun j => mem_seq_single i j
  rw [SimpleGraph.klrUnit, hs, finsum_mem_singleton, phi_idem, if_pos rfl]

/-- `R(i)` acts on `k` through `phi`. -/
@[instance_reducible]
def moduleK : Module (G.KlrHull k (Finsupp.single i 1).degree) k :=
  Module.compHom k (phi G k i).toRingHom

attribute [local instance] moduleK

/-- `L(i)`: `k` in degree `0`, `1_{(i)}` acting by `1`, the dot by `0`. -/
def oneStrand : G.GradedKlrModule.{u} k (Finsupp.single i 1) where
  carrier := k
  instTower := ⟨fun c a x => show phi G k i (c • a) * x = c * (phi G k i a * x) by
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
  grading d := if d = 0 then ⊤ else ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun d => by
      by_cases hd : d = 0
      · subst hd
        rw [iSup₂_eq_bot.2 fun j hj => if_neg hj]
        exact disjoint_bot_right
      · show Disjoint (if d = 0 then ⊤ else ⊥) _
        rw [if_neg hd]
        exact disjoint_bot_left)
    (eq_top_iff.2 (le_iSup_of_le 0 (by rw [if_pos rfl])))
  gen_smul_mem g d x hx := by
    cases g with
    | idem j =>
      show phi G k i _ * x ∈ _
      rw [show G.klrDegree (Gen.idem j) = 0 from rfl, add_zero]
      simpa only [smul_eq_mul] using Submodule.smul_mem _ (phi G k i (Hull.gen _ _ ∅ (.idem j))) hx
    | dot a j =>
      show phi G k i _ * x ∈ _
      rw [phi_dot, zero_mul]
      exact Submodule.zero_mem _
    | cross c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
  klrUnit_smul x := show phi G k i (G.klrUnit k _) * x = x by rw [phi_klrUnit, one_mul]

omit [DecidableEq I] in
variable (ν : I →₀ ℕ) in
/-- The zero graded module (carrier `PUnit`). -/
def zeroModule : G.GradedKlrModule.{u} k ν where
  carrier := PUnit
  grading _ := ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun _ => disjoint_bot_left) (eq_top_iff.2 fun x _ => (Submodule.mem_iSup_of_mem 0
      ((Submodule.mem_bot k).2 (Subsingleton.elim (α := PUnit) x 0))))
  gen_smul_mem _ _ _ _ := (Submodule.mem_bot k).2 (Subsingleton.elim _ _)
  klrUnit_smul _ := Subsingleton.elim _ _

/-- `Δ_i L(i) = L(i)`: the one-letter sequence `(i)` ends in `i`.
Catalogue: qt-def-the-functors-i-and-i-n-restriction-to-the-i-string-truncatio. -/
theorem stringTruncation_oneStrand : (oneStrand G k i).stringTruncation i 1 = ⊤ :=
  eq_top_iff.2 fun x _ => Submodule.subset_span ⟨fun _ => i, (mem_seq_single i _).2 rfl,
    by simp [Finsupp.degree_single], fun _ _ => rfl, x,
    show x = phi G k i (Hull.gen _ _ ∅ (.idem fun _ => i)) • x by
      rw [phi_idem, if_pos rfl, one_smul]⟩

/-- `Δ_{i^2} L(i) = 0`: no sequence of length `1` ends in `i i`.
Catalogue: qt-def-the-functors-i-and-i-n-restriction-to-the-i-string-truncatio. -/
theorem stringTruncation_oneStrand_two : (oneStrand G k i).stringTruncation i 2 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro x ⟨j, -, h, -⟩
  exact absurd h (by simp [Finsupp.degree_single])

/-- `Δ_j L(i) = 0` for `j ≠ i`.
Catalogue: qt-def-the-functors-i-and-i-n-restriction-to-the-i-string-truncatio. -/
theorem stringTruncation_oneStrand_ne (j : I) (hj : j ≠ i) :
    (oneStrand G k i).stringTruncation j 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro x ⟨j', hs, -, ht, -⟩
  have h := ht ⟨0, by simp [Finsupp.degree_single]⟩ (by simp [Finsupp.degree_single])
  rw [(mem_seq_single i j').1 hs] at h
  exact absurd h.symm hj

/-- `ε_i(L(i)) = 1`.
Catalogue: qt-def-i-m-the-maximal-i-string-length-of-m. -/
theorem epsilon_oneStrand : (oneStrand G k i).epsilon i = 1 := by
  unfold GradedKlrModule.epsilon
  rw [Finsupp.single_eq_same]
  exact Nat.findGreatest_eq (by
    rw [stringTruncation_oneStrand]; exact top_ne_bot (α := Submodule k k))

/-- `ε_j(L(i)) = 0` for `j ≠ i`.
Catalogue: qt-def-i-m-the-maximal-i-string-length-of-m. -/
theorem epsilon_oneStrand_ne (j : I) (hj : j ≠ i) : (oneStrand G k i).epsilon j = 0 := by
  unfold GradedKlrModule.epsilon
  rw [Finsupp.single_apply, if_neg hj.symm, Nat.findGreatest_zero]

omit [DecidableEq I] in
/-- `ε_i(0) = 0`, although `ν_i = 1`.
Catalogue: qt-def-i-m-the-maximal-i-string-length-of-m. -/
theorem epsilon_zero : (zeroModule G k (Finsupp.single i 1)).epsilon i = 0 := by
  unfold GradedKlrModule.epsilon
  refine Nat.findGreatest_eq_zero_iff.2 ?_
  intro n _ _ h
  have : Subsingleton (zeroModule G k (Finsupp.single i 1)).carrier :=
    inferInstanceAs (Subsingleton PUnit)
  exact h (Submodule.eq_bot_of_subsingleton ..)

/-- `L(i){1}` is not balanced: `L(i){1}_1 ≠ 0` but `(L(i){1}^{*ψ})_1 = (L(i){1}_{-1})^* = 0`.
Catalogue: qt-def-balanced-canonical-grading-normalization-of-s-b. -/
theorem not_isBalanced_shift (ψ : G.KlrHull k (Finsupp.single i 1).degree →+*
    (G.KlrHull k (Finsupp.single i 1).degree)ᵐᵒᵖ) :
    ¬ ((oneStrand G k i).shift 1).IsBalanced ψ := by
  rintro ⟨e, he⟩
  have hall : ∀ w : k, w ∈ ((oneStrand G k i).shift 1).grading 1 := fun w => by
    show w ∈ (if (1 : ℤ) - 1 = 0 then ⊤ else ⊥ : Submodule k k)
    rw [if_pos (sub_self 1)]
    exact Submodule.mem_top
  have h2 : (e (1 : k) : Module.Dual k ((oneStrand G k i).shift 1).carrier) ∈
      (⨆ (d : ℤ) (_ : d ≠ -1), ((oneStrand G k i).shift 1).grading d).dualAnnihilator :=
    (he 1 (1 : k)).1 (hall 1)
  have h4 : (e (1 : k) : Module.Dual k ((oneStrand G k i).shift 1).carrier) = 0 :=
    LinearMap.ext fun w => ((Submodule.mem_dualAnnihilator _).1 h2 w
      (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) (hall w)))).trans
        (LinearMap.zero_apply w).symm
  exact one_ne_zero (α := k) (e.injective (h4.trans (map_zero e).symm))

/-- `phi` kills the parts of nonzero degree of `R(i)`: a word of generators of nonzero degree
contains a dot. -/
theorem phi_eq_zero_of_mem {d : ℤ} (hd : d ≠ 0) {b : G.KlrHull k (Finsupp.single i 1).degree}
    (hb : b ∈ G.klrGradedPart k (Finsupp.single i 1).degree d) : phi G k i b = 0 := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [map_list_prod, List.map_map]
    by_contra hne
    refine hd (hl ▸ List.sum_eq_zero fun z hz => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hz
    cases g with
    | idem j => rfl
    | dot a j => exact absurd (List.prod_eq_zero (List.mem_map.2 ⟨_, hg, phi_dot G k i a j⟩)) hne
    | cross c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- `phi ∘ ψ = phi` for `ψ` of KL's kind: `ψ` fixes `1_j` and keeps the dot in degree `2`. -/
theorem phi_psi (ψ : G.KlrAntiinvolution k (Finsupp.single i 1))
    (b : G.KlrHull k (Finsupp.single i 1).degree) : phi G k i (ψ.1 b).unop = phi G k i b := by
  let χ : G.KlrHull k (Finsupp.single i 1).degree →ₐ[k] k :=
    { toFun := fun b => phi G k i (ψ.1 b).unop
      map_one' := by rw [map_one, MulOpposite.unop_one, map_one]
      map_mul' := fun a b => by rw [map_mul, MulOpposite.unop_mul, map_mul, mul_comm]
      map_zero' := by rw [map_zero, MulOpposite.unop_zero, map_zero]
      map_add' := fun a b => by rw [map_add, MulOpposite.unop_add, map_add]
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, ψ.2.1, map_one, MulOpposite.unop_smul,
          MulOpposite.unop_one, map_smul, map_one, Algebra.algebraMap_eq_smul_one] }
  have hχ : χ = phi G k i :=
    RingQuot.ringQuot_ext' k _ _ <| FreeAlgebra.hom_ext <| funext fun g => by
      simp only [Function.comp_apply, AlgHom.comp_apply]
      change phi G k i (ψ.1 (Hull.gen _ _ ∅ g)).unop = phi G k i (Hull.gen _ _ ∅ g)
      cases g with
      | idem j => rw [ψ.2.2.1 j, MulOpposite.unop_op]
      | dot a j =>
        have hmem : (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k (Finsupp.single i 1).degree) ∈
            G.klrGradedPart k _ (G.klrDegree (Gen.dot a j)) :=
          Submodule.subset_span ⟨[.dot a j], by simp, by simp⟩
        rw [phi_dot, phi_eq_zero_of_mem G k i (by simp [SimpleGraph.klrDegree])
          (ψ.2.2.2.2.1 _ _ hmem)]
      | cross c _ => exact absurd c.2 (by simp [Finsupp.degree_single])
  exact AlgHom.congr_fun hχ b

/-- `x ↦ (y ↦ xy)`, the iso `L(i) ≅ L(i)^{*ψ}` for `ψ` of KL's kind. -/
def oneStrandDualEquiv (ψ : G.KlrAntiinvolution k (Finsupp.single i 1)) :
    k ≃ₗ[G.KlrHull k (Finsupp.single i 1).degree] (oneStrand G k i).finDual ψ.1 where
  toFun x := (x • LinearMap.id : Module.Dual k k)
  map_add' x y := add_smul x y LinearMap.id
  map_smul' b x := LinearMap.ext fun y => by
    change phi G k i b * x * y = x * (phi G k i (ψ.1 b).unop * y)
    rw [phi_psi]; ring
  invFun φ := (show Module.Dual k k from φ) 1
  left_inv x := mul_one x
  right_inv φ := by
    let φ' : Module.Dual k k := φ
    show (φ' 1 • LinearMap.id : Module.Dual k k) = φ'
    exact LinearMap.ext fun y => by
      rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_comm, ← smul_eq_mul,
        ← map_smul, smul_eq_mul, mul_one]

/-- `L(i)` is balanced for `ψ` of KL's kind: `x ↦ (y ↦ xy)` is a graded iso `L(i) ≅ L(i)^{*ψ}`.
Catalogue: qt-def-balanced-canonical-grading-normalization-of-s-b. -/
theorem isBalanced_oneStrand (ψ : G.KlrAntiinvolution k (Finsupp.single i 1)) :
    (oneStrand G k i).IsBalanced ψ.1 := by
  refine ⟨oneStrandDualEquiv G k i ψ, fun d x => ?_⟩
  have hg : (oneStrand G k i).grading d = if d = 0 then ⊤ else ⊥ := rfl
  rw [hg]
  unfold GradedKlrModule.finDualGradedPart
  by_cases hd : d = 0
  · subst hd
    have hs : (⨆ (c : ℤ) (_ : c ≠ -0), (oneStrand G k i).grading c) = ⊥ :=
      iSup₂_eq_bot.2 fun c hc => show (if c = 0 then ⊤ else ⊥ : Submodule k k) = ⊥ from
        if_neg (by simpa using hc)
    rw [if_pos rfl, hs, Submodule.dualAnnihilator_bot]
    exact iff_of_true Submodule.mem_top trivial
  · have hs : (⨆ (c : ℤ) (_ : c ≠ -d), (oneStrand G k i).grading c) = ⊤ :=
      eq_top_iff.2 (le_iSup₂_of_le (f := fun c (_ : c ≠ -d) => (oneStrand G k i).grading c) 0
        (by simpa using hd) (show ⊤ ≤ (if (0 : ℤ) = 0 then ⊤ else ⊥ : Submodule k k) by
          rw [if_pos rfl]))
    rw [if_neg hd, hs, Submodule.dualAnnihilator_top, Submodule.mem_bot]
    have hb : ∀ y : Module.Dual k (oneStrand G k i).carrier, y ∈ (⊥ : Submodule k _) ↔ y = 0 :=
      fun y => Submodule.mem_bot k
    exact ⟨fun h => (hb (oneStrandDualEquiv G k i ψ x)).2 (by subst h; exact map_zero _),
      fun h => (oneStrandDualEquiv G k i ψ).injective (((hb _).1 h).trans (map_zero _).symm)⟩

omit [DecidableEq I] in
variable (ν : I →₀ ℕ) in
/-- The zero module is balanced, for any `ψ`.
Catalogue: qt-def-balanced-canonical-grading-normalization-of-s-b. -/
theorem isBalanced_zeroModule (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) :
    (zeroModule G k ν).IsBalanced ψ := by
  have : Subsingleton (zeroModule G k ν).carrier := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton ((zeroModule G k ν).finDual ψ) :=
    inferInstanceAs (Subsingleton (Module.Dual k (zeroModule G k ν).carrier))
  refine ⟨LinearEquiv.ofSubsingleton _ _, fun d x => iff_of_true ?_ ?_⟩
  · rw [Subsingleton.elim x 0]
    exact zero_mem _
  · have h0 : ∀ z : Module.Dual k (zeroModule G k ν).carrier,
        z ∈ (zeroModule G k ν).finDualGradedPart d := fun z => Subsingleton.elim 0 z ▸ zero_mem _
    exact h0 _

omit [DecidableEq I] in
/-- `L(i){1}` in `R(i)-mod` (`k` is cyclic over `R(i)`). -/
def oneStrandShift : G.KlrMod.{u} k (Finsupp.single i 1) :=
  ⟨(oneStrand G k i).shift 1, by
    have : Module.Finite k ((oneStrand G k i).shift 1).carrier :=
      inferInstanceAs (Module.Finite k k)
    exact Module.Finite.of_restrictScalars_finite k _ _⟩

/-- No `p : P → L(i){1}` is a balanced cover, for any `ψ`: `L(i){1}` is not balanced.
Catalogue: qt-def-balanced-canonical-grading-normalization-of-s-b. -/
theorem not_isBalancedCover_shift (ψ : G.KlrHull k (Finsupp.single i 1).degree →+*
    (G.KlrHull k (Finsupp.single i 1).degree)ᵐᵒᵖ) {P : G.KlrMod.{u} k (Finsupp.single i 1)}
    (p : P ⟶ oneStrandShift G k i) : ¬ KlrMod.IsBalancedCover ψ p :=
  fun h => not_isBalanced_shift G k i ψ h.2.2

/-- `L(i){1}` is never `S_b`: no projective `P` and no `p : P → L(i){1}` satisfy the law
`isBalancedCover` of `KlrProjectiveBasis`, for any family `ψ` of KL's kind.
Catalogue: qt-con-basis-p-b-of-a-f-from-indecomposable-projectives. -/
theorem not_isBalancedCover_pmod_shift (ψ : ∀ ν, G.KlrAntiinvolution k ν)
    (P : G.KlrPMod.{u} k (Finsupp.single i 1)) (p : P.obj ⟶ oneStrandShift G k i) :
    ¬ KlrMod.IsBalancedCover (ψ _).1 p :=
  not_isBalancedCover_shift G k i _ p

end OneStrand

section Parabolic

variable {I : Type u} {G : SimpleGraph I} {k : Type u} [Field k]

/-- `Seq(ν)` is finite. -/
theorem finite_seq (m : ℕ) (ν : I →₀ ℕ) : (KLR.seq m ν).Finite :=
  (Set.Finite.pi (t := fun _ : Fin m => (ν.support : Set I)) fun _ => ν.support.finite_toSet).subset
    fun i (hi : Finset.univ.val.map i = _) a _ => by
      have : i a ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val a)
      rw [hi, Finsupp.mem_toMultiset] at this
      exact this

/-- `Res_{ν₁,ν₂}` (so `Δ_{i^n}` at `ν₂ = ni`) truncates by
`ι(1) = Σ_{a ∈ Seq(ν₁), b ∈ Seq(ν₂)} 1_{ab}`.
Catalogue: qt-def-the-functors-i-and-i-n-restriction-to-the-i-string-truncatio. -/
theorem parabolic_one_eq_sum {ν₁ ν₂ μ : I →₀ ℕ} {h : ν₁ + ν₂ = μ}
    (ι : G.KlrParabolicInclusion k ν₁ ν₂ μ h) :
    ι.toHom 1 = ∑ a ∈ (finite_seq _ ν₁).toFinset, ∑ b ∈ (finite_seq _ ν₂).toFinset,
      (Hull.gen _ _ ∅ (.idem (Fin.append a b ∘ Fin.cast (by rw [← h, map_add]))) :
        G.KlrHull k μ.degree) := by
  rw [Algebra.TensorProduct.one_def, ι.map_unit_right, ι.map_unit_left, SimpleGraph.klrUnit,
    SimpleGraph.klrUnit, finsum_mem_eq_finite_toFinset_sum _ (finite_seq _ _),
    finsum_mem_eq_finite_toFinset_sum _ (finite_seq _ _), TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun b hb => ι.map_sideLeft (.idem a) b
    ((finite_seq _ _).mem_toFinset.1 ha) ((finite_seq _ _).mem_toFinset.1 hb)

/-- The concatenation `ij` of `i ∈ Seq(ν)` and `j ∈ Seq(ν')` lies in `Seq(ν + ν')`. -/
theorem append_mem_seq {ν ν' μ : I →₀ ℕ} (h : ν + ν' = μ) (hd : ν.degree + ν'.degree = μ.degree)
    {i : Fin ν.degree → I} {j : Fin ν'.degree → I} (hi : i ∈ KLR.seq _ ν)
    (hj : j ∈ KLR.seq _ ν') : Fin.append i j ∘ Fin.cast hd.symm ∈ KLR.seq _ μ := by
  have hi' : Finset.univ.val.map i = Finsupp.toMultiset ν := hi
  have hj' : Finset.univ.val.map j = Finsupp.toMultiset ν' := hj
  show Finset.univ.val.map _ = _
  rw [Fin.univ_val_map] at hi' hj' ⊢
  rw [← show Finsupp.toMultiset (ν + ν') = Finsupp.toMultiset μ by rw [h], map_add, ← hi', ← hj',
    Multiset.coe_add, ← List.ofFn_fin_append]
  exact congrArg _ (List.ofFn_congr hd (Fin.append i j)).symm

/-- `1_i 1_j = δ_{ij} 1_i` in the hull. -/
theorem idem_mul_idem [DecidableEq I] {m : ℕ} (i j : Fin m → I) :
    (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k m) * Hull.gen _ _ ∅ (.idem j) =
      if i = j then Hull.gen _ _ ∅ (.idem i) else 0 := by
  have := RingQuot.mkAlgHom_rel k (s := fun a b => Rel (G.klrQ.map
    (MvPolynomial.map (Int.castRingHom k))) a b ∨ a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0)
    (Or.inl (Rel.idem i j))
  simp only [Hull.gen, ← map_mul, this]
  split_ifs <;> simp only [map_zero]

/-- `Seq(ni) = {i^n}`. -/
theorem mem_seq_single_iff {i : I} {n : ℕ} (b : Fin (Finsupp.single i n).degree → I) :
    b ∈ KLR.seq _ (Finsupp.single i n) ↔ b = fun _ => i := by
  show Finset.univ.val.map b = _ ↔ _
  rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton]
  constructor
  · intro h
    funext a
    have : b a ∈ Finset.univ.val.map b := Multiset.mem_map_of_mem _ (Finset.mem_univ_val a)
    rw [h] at this
    exact Multiset.eq_of_mem_replicate this
  · rintro rfl
    rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Finsupp.degree_single]

/-- `Δ_{i^n}M` is the carrier of `Res_{ν-ni,ni} M`: `x ∈ Δ_{i^n}M ↔ ι(1) x = x`, for any parabolic
inclusion `ι` at `(ν - ni, ni)`.
Catalogue: qt-def-the-functors-i-and-i-n-restriction-to-the-i-string-truncatio. -/
theorem mem_stringTruncation_iff {ν : I →₀ ℕ} (M : G.GradedKlrModule.{v} k ν) (i : I) (n : ℕ)
    (h : Finsupp.single i n ≤ ν)
    (ι : G.KlrParabolicInclusion k (ν - Finsupp.single i n) (Finsupp.single i n) ν
      (tsub_add_cancel_of_le h)) (x : M.carrier) :
    x ∈ M.stringTruncation i n ↔ ι.toHom 1 • x = x := by
  classical
  set ν₁ := ν - Finsupp.single i n
  have hd : ν₁.degree + (Finsupp.single i n).degree = ν.degree := by
    rw [← map_add, tsub_add_cancel_of_le h]
  have hn : (Finsupp.single i n).degree = n := Finsupp.degree_single i n
  let c : Fin (Finsupp.single i n).degree → I := fun _ => i
  let w : (Fin ν₁.degree → I) → Fin ν.degree → I := fun a => Fin.append a c ∘ Fin.cast hd.symm
  have hS₂ : (finite_seq _ (Finsupp.single i n)).toFinset = {c} :=
    Finset.ext fun b => by rw [Set.Finite.mem_toFinset, Finset.mem_singleton, mem_seq_single_iff]
  have he : ι.toHom 1 = ∑ a ∈ (finite_seq _ ν₁).toFinset,
      (Hull.gen _ _ ∅ (.idem (w a)) : G.KlrHull k ν.degree) := by
    rw [parabolic_one_eq_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hS₂, Finset.sum_singleton]
  have hw_tail (a : Fin ν₁.degree → I) (p : Fin ν.degree) (hp : ν.degree ≤ p.1 + n) :
      w a p = i := by
    show Fin.append a c (Fin.cast hd.symm p) = i
    have hp' : ν₁.degree ≤ (Fin.cast hd.symm p).1 := by simp only [Fin.val_cast]; omega
    rw [← Fin.natAdd_subNat_cast hp', Fin.append_right]
  have hw_seq {a : Fin ν₁.degree → I} (ha : a ∈ KLR.seq _ ν₁) : w a ∈ KLR.seq _ ν :=
    append_mem_seq (tsub_add_cancel_of_le h) hd ha
      ((mem_seq_single_iff c).2 rfl)
  have hw_inj {a a' : Fin ν₁.degree → I} (haa : w a = w a') : a = a' := funext fun p => by
    have := congrFun haa (Fin.cast hd (Fin.castAdd _ p))
    simpa [w, Fin.append_left] using this
  have hw_surj {j : Fin ν.degree → I} (hj : j ∈ KLR.seq _ ν)
      (ht : ∀ p : Fin ν.degree, ν.degree ≤ p.1 + n → j p = i) :
      ∃ a ∈ KLR.seq _ ν₁, w a = j := by
    let a : Fin ν₁.degree → I := fun p => j (Fin.cast hd (Fin.castAdd _ p))
    have hwa : w a = j := funext fun p => by
      by_cases hp : p.1 < ν₁.degree
      · show Fin.append a c (Fin.cast hd.symm p) = j p
        rw [show Fin.cast hd.symm p = Fin.castAdd _ ⟨p.1, hp⟩ from Fin.ext rfl, Fin.append_left]
        exact congrArg j (Fin.ext rfl)
      · rw [hw_tail a p (by omega), ht p (by omega)]
    refine ⟨a, ?_, hwa⟩
    have hj' : Finset.univ.val.map j = Finsupp.toMultiset ν := hj
    have hc : Finset.univ.val.map c = Finsupp.toMultiset (Finsupp.single i n) :=
      (mem_seq_single_iff c).2 rfl
    show Finset.univ.val.map a = _
    rw [← hwa, Fin.univ_val_map] at hj'
    rw [Fin.univ_val_map] at hc ⊢
    have : (↑(List.ofFn (w a)) : Multiset I) = ↑(List.ofFn a) + ↑(List.ofFn c) := by
      rw [Multiset.coe_add, ← List.ofFn_fin_append]
      exact congrArg _ (List.ofFn_congr hd.symm (w a))
    rw [this, hc, ← tsub_add_cancel_of_le h, map_add] at hj'
    exact add_right_cancel hj'
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, -, ht, y, rfl⟩ := hx
      obtain ⟨a₀, ha₀, rfl⟩ := hw_surj hj ht
      rw [smul_smul, he, Finset.sum_mul, Finset.sum_eq_single a₀
        (fun a _ ha => by rw [idem_mul_idem,
          if_neg fun h' => ha (hw_inj h')])
        (fun h' => absurd ((finite_seq _ _).mem_toFinset.2 ha₀) h'),
        idem_mul_idem, if_pos rfl]
    | zero => exact smul_zero _
    | add x y _ _ hx hy => rw [smul_add, hx, hy]
    | smul r x _ hx => rw [smul_comm, hx]
  · intro hx
    rw [← hx, he, Finset.sum_smul]
    refine Submodule.sum_mem _ fun a ha => Submodule.subset_span ?_
    exact ⟨w a, hw_seq ((finite_seq _ _).mem_toFinset.1 ha), by omega, hw_tail a, x, rfl⟩

end Parabolic

section Zero

variable {I : Type u} {G : SimpleGraph I} {k : Type u} [CommRing k] {ν : I →₀ ℕ}

/-- `Δ_{i^0} M = M`: every sequence ends in the empty string of `i`s (`1_ν` acts as `1`).
Catalogue: qt-def-the-functors-i-and-i-n-restriction-to-the-i-string-truncatio. -/
theorem stringTruncation_zero (M : G.GradedKlrModule.{v} k ν) (i : I) :
    M.stringTruncation i 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← M.klrUnit_smul x, SimpleGraph.klrUnit,
    finsum_mem_eq_finite_toFinset_sum _ (finite_seq _ ν), Finset.sum_smul]
  refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ?_
  exact ⟨j, (finite_seq _ ν).mem_toFinset.1 hj, Nat.zero_le _, fun a ha => absurd ha (by omega),
    x, rfl⟩

end Zero

section OneLetter

variable {I : Type u} (G : SimpleGraph I) (k : Type u) [Field k] (i : I)

open scoped Classical in
/-- `R(1) → k`: `1_{(i)} ↦ 1`, the other idempotents and the dot `↦ 0` (one strand). -/
def phiOne : G.KlrHull k 1 →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => match g with
      | .idem j => if j = (fun _ => i) then 1 else 0
      | .dot _ _ => 0
      | .cross _ _ => 0, by
    rintro x y (h | ⟨h, -⟩)
    · cases h with
      | idem j j' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp_all [FreeAlgebra.lift_ι_apply]
      | cross c _ => exact absurd c.2 (by omega)
      | quad c _ => exact absurd c.2 (by omega)
      | far c _ _ _ => exact absurd c.2 (by omega)
      | braid c _ _ _ => exact absurd c.2 (by omega)
      | mixed c _ _ => exact absurd c.2 (by omega)
      | _ => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero, zero_mul]
    · exact absurd h (Set.notMem_empty _)⟩

open scoped Classical in
/-- `phiOne(1_j) = [j = (i)]`. -/
theorem phiOne_idem (j : Fin 1 → I) :
    phiOne G k i (Hull.gen _ _ ∅ (.idem j)) = if j = (fun _ => i) then 1 else 0 := by
  simp only [Hull.gen, phiOne, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `ψ(1_{(i)}) = 1_{(i)}`: one strand has no crossings and no dots. -/
theorem klrDividedIdempotentFlip_single :
    G.klrDividedIdempotentFlip k [(i, 1)] = Hull.gen _ _ ∅ (.idem fun _ => i) := by
  have he : KLR.expand [(i, 1)] = fun _ => i := funext fun a => by
    simp [KLR.expand]
  have hw : (KLR.youngLongestWord ([(i, 1)].map Prod.snd)).reverse = [] := rfl
  simp only [klrDividedIdempotentFlip, klrDividedCrossings, klrDividedDots, hw, he,
    List.map_nil, List.prod_nil, one_mul]
  have hd : ∀ a : ℕ,
      (List.flatMap (fun p => (List.range p.2).reverse) [(i, 1)]).getD a 0 = 0 := fun a => by
    rcases a with _ | a <;> rfl
  simp only [hd, pow_zero, List.ofFn_const, List.prod_replicate, one_pow, one_mul]

/-- `ψ(1_{(i)}) ≠ 0` over a field: `phiOne` sends it to `1`. -/
theorem klrDividedIdempotentFlip_single_ne_zero :
    G.klrDividedIdempotentFlip k [(i, 1)] ≠ 0 := fun h => by
  classical
  have h1 : phiOne G k i (G.klrDividedIdempotentFlip k [(i, 1)]) = 1 := by
    rw [klrDividedIdempotentFlip_single]
    exact (phiOne_idem G k i _).trans (if_pos rfl)
  rw [h] at h1
  exact zero_ne_one ((map_zero (phiOne G k i)).symm.trans h1)

/-- On at most one strand every element commutes with every idempotent (there are no crossings,
and `x_{a,j} = 1_j x_{a,j} 1_j`). -/
theorem commute_idem {m : ℕ} (hm : m ≤ 1) (l : Fin m → I) (r : G.KlrHull k m) :
    Commute r (Hull.gen _ _ ∅ (.idem l)) := by
  classical
  obtain ⟨r, rfl⟩ := RingQuot.mkAlgHom_surjective k _ r
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left c _
  | grade1 g =>
    change Commute (Hull.gen _ _ ∅ g : G.KlrHull k m) _
    have hidem : ∀ (a b : Fin m → I) (y : G.KlrHull k m),
        (Hull.gen _ _ ∅ (.idem a) : G.KlrHull k m) * (Hull.gen _ _ ∅ (.idem b) * y) =
          if a = b then Hull.gen _ _ ∅ (.idem a) * y else 0 := fun a b y => by
      rw [← mul_assoc, idem_mul_idem]
      split_ifs <;> simp only [zero_mul]
    cases g with
    | idem j =>
      show _ * _ = _ * _
      rw [idem_mul_idem, idem_mul_idem]
      by_cases h : j = l
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    | dot a j =>
      have hd := RingQuot.mkAlgHom_rel k (s := fun a b => Rel (G.klrQ.map
        (MvPolynomial.map (Int.castRingHom k))) a b ∨ a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧
          b = 0) (Or.inl (Rel.dot a j))
      have hd' : (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k m) = Hull.gen _ _ ∅ (.idem j) *
          Hull.gen _ _ ∅ (.dot a j) * Hull.gen _ _ ∅ (.idem j) := by
        simpa only [Hull.gen, map_mul] using hd
      show _ * _ = _ * _
      rw [hd']
      by_cases h : j = l
      · subst h
        simp only [mul_assoc, idem_mul_idem, hidem, if_true]
      · simp only [mul_assoc, idem_mul_idem, hidem, if_neg h, if_neg (Ne.symm h), mul_zero]
    | cross c _ => exact absurd c.2 (by omega)
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

end OneLetter

section ZeroTarget

variable {I : Type u} {G : SimpleGraph I} {k : Type u} [CommRing k] {ν : I →₀ ℕ}

/-- No `p : P → S` with `S = 0` is a balanced cover, for any `ψ`: the zero object is not simple.
Catalogue: qt-def-balanced-canonical-grading-normalization-of-s-b. -/
theorem not_isBalancedCover_of_subsingleton
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) {P S : G.KlrMod.{v} k ν}
    (hS : Subsingleton S.obj.carrier) (p : P ⟶ S) : ¬ KlrMod.IsBalancedCover ψ p := fun h => by
  have := h.2.1
  exact id_nonzero S (InducedCategory.hom_ext (GradedKlrModule.Hom.ext
    (LinearMap.ext fun _ => Subsingleton.elim _ _)))

/-- `S_b ≠ 0`: no projective `P` and no `p : P → S` with `S = 0` satisfy the law
`isBalancedCover` of `KlrProjectiveBasis`, for any family `ψ` of KL's kind.
Catalogue: qt-con-basis-p-b-of-a-f-from-indecomposable-projectives. -/
theorem not_isBalancedCover_pmod_of_subsingleton (ψ : ∀ ν, G.KlrAntiinvolution k ν)
    (P : G.KlrPMod.{v} k ν) {S : G.KlrMod.{v} k ν} (hS : Subsingleton S.obj.carrier)
    (p : P.obj ⟶ S) : ¬ KlrMod.IsBalancedCover (ψ ν).1 p :=
  not_isBalancedCover_of_subsingleton _ hS p

end ZeroTarget

section Induce

variable {I : Type u} (G : SimpleGraph I) (k : Type u) [Field k]
  (ι : ∀ ν ν' μ h, G.KlrParabolicInclusion k ν ν' μ h)

attribute [local instance] ModuleCat.algebraModule

/-- `(a ⊗ b)(x ⊗ y) = ax ⊗ by` on `X ⊠ Y`.
Catalogue: qt-con-divided-power-induction-functors-f-i-a-and-f-theta. -/
theorem externalTensor_smul_tmul {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B) (a : A) (b : B) (x : X) (y : Y) :
    (a ⊗ₜ[k] b) • (show ModuleCat.externalTensor k X Y from x ⊗ₜ[k] y) =
      (show ModuleCat.externalTensor k X Y from (a • x) ⊗ₜ[k] (b • y)) :=
  rfl

/-- `(- ⊠ Y)(X) = X ⊠ Y` as an `A ⊗_k B`-module: `(a ⊗ b)(x ⊗ y) = ax ⊗ by`.
Catalogue: qt-con-divided-power-induction-functors-f-i-a-and-f-theta. -/
theorem externalTensorLeft_obj_smul_tmul {A B : Type u} [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B) (a : A) (b : B) (x : X) (y : Y) :
    (a ⊗ₜ[k] b) • (show (ModuleCat.externalTensorLeft k Y).obj X from x ⊗ₜ[k] y) =
      (show (ModuleCat.externalTensorLeft k Y).obj X from (a • x) ⊗ₜ[k] (b • y)) :=
  rfl

/-- `(- ⊠ Y)(f) = f ⊗ 1`: `x ⊗ y ↦ f x ⊗ y`.
Catalogue: qt-con-divided-power-induction-functors-f-i-a-and-f-theta. -/
theorem externalTensorLeft_map_tmul {A B : Type u} [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] (Y : ModuleCat.{u} B) {X X' : ModuleCat.{u} A} (f : X ⟶ X') (x : X) (y : Y) :
    ((ModuleCat.externalTensorLeft k Y).map f).hom
        (show (ModuleCat.externalTensorLeft k Y).obj X from x ⊗ₜ[k] y) =
      (show (ModuleCat.externalTensorLeft k Y).obj X' from f.hom x ⊗ₜ[k] y) :=
  rfl

/-- Over a field, `X ⊠ Y ≠ 0` when `X ≠ 0` and `Y ≠ 0`.
Catalogue: qt-con-divided-power-induction-functors-f-i-a-and-f-theta. -/
theorem externalTensorLeft_obj_nontrivial {A B : Type u} [Ring A] [Ring B] [Algebra k A]
    [Algebra k B] (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B) [Nontrivial X] [Nontrivial Y] :
    Nontrivial ((ModuleCat.externalTensorLeft k Y).obj X) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  exact TensorProduct.nontrivial_of_linearMap_injective_of_flat_left k X Y
    (LinearMap.toSpanSingleton k Y y) (smul_left_injective k hy)

end Induce

section Classes

variable {I : Type u} {G : SimpleGraph I} {k : Type u} [Field k] [DecidableEq I]

/-- `[P_b]` is the class of `P_b` itself (no shift), in the summand `K₀(R(|b|))`.
Catalogue: qt-con-basis-p-b-of-a-f-from-indecomposable-projectives. -/
theorem classes_apply {ψ : ∀ ν, G.KlrAntiinvolution k ν} (B : G.KlrProjectiveBasis.{u, v} k ψ)
    (b : G.KlrSimpleLabels.{v} k) :
    B.classes b = DirectSum.of (fun ν => G.KlrK0.{v} k ν) b.1
      (QuotientAddGroup.mk (FreeAbelianGroup.of (B.proj b))) :=
  rfl

omit [DecidableEq I] in
/-- A balanced cover has a simple target.
Catalogue: qt-def-balanced-canonical-grading-normalization-of-s-b. -/
theorem IsBalancedCover.simple {ν : I →₀ ℕ} {ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ}
    {P S : G.KlrMod.{v} k ν} {p : P ⟶ S} (h : KlrMod.IsBalancedCover ψ p) : Simple S :=
  h.2.1

omit [DecidableEq I] in
variable (G k) in
/-- The zero module (carrier `PUnit`) as an object of `R(ν)-pmod`. -/
def zeroKlrPMod (ν : I →₀ ℕ) : G.KlrPMod.{v} k ν :=
  ⟨⟨{ carrier := PUnit
      grading := fun _ => ⊥
      isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (fun _ => disjoint_bot_left) (eq_top_iff.2 fun x _ => (Submodule.mem_iSup_of_mem 0
          ((Submodule.mem_bot k).2 (Subsingleton.elim (α := PUnit) x 0))))
      gen_smul_mem := fun _ _ _ _ => (Submodule.mem_bot k).2 (Subsingleton.elim _ _)
      klrUnit_smul := fun _ => Subsingleton.elim _ _ }, inferInstanceAs (Module.Finite _ PUnit)⟩,
    ⟨fun _ _ _ => ⟨0, InducedCategory.hom_ext (GradedKlrModule.Hom.ext (LinearMap.ext fun x => by
      obtain rfl : x = 0 := Subsingleton.elim (α := PUnit) x 0
      rw [map_zero, map_zero]))⟩⟩⟩

omit [DecidableEq I] in
/-- `[0] = 0` in `K₀(R(ν))`. -/
theorem klrK0_zero (ν : I →₀ ℕ) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of (zeroKlrPMod G k ν)) : G.KlrK0.{v} k ν) = 0 := by
  have h : FreeAbelianGroup.of (zeroKlrPMod G k ν) - FreeAbelianGroup.of (zeroKlrPMod G k ν) -
      FreeAbelianGroup.of (zeroKlrPMod G k ν) ∈
        GradedKlrModule.exactRelations fun P : G.KlrPMod.{v} k ν => P.obj.obj :=
    AddSubgroup.subset_closure ⟨_, _, _, ⟨0, fun _ _ _ => zero_mem _⟩,
      ⟨0, fun _ _ _ => zero_mem _⟩, fun x y _ => Subsingleton.elim (α := PUnit) x y,
      fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩,
      by ext x; exact ⟨fun _ => LinearMap.mem_ker.2 (Subsingleton.elim (α := PUnit) _ _),
        fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩, rfl⟩
  rw [sub_self, zero_sub] at h
  exact (QuotientAddGroup.eq_zero_iff _).2 (neg_mem_iff.1 h)

omit [DecidableEq I] in
/-- A bijective graded map of projectives identifies their classes in `K₀(R(ν))`. -/
theorem klrK0_eq_of_bijective {ν : I →₀ ℕ} {P Q : G.KlrPMod.{v} k ν}
    (f : GradedKlrModule.Hom P.obj.obj Q.obj.obj) (hf : Function.Bijective f.hom) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of P) : G.KlrK0.{v} k ν) =
      QuotientAddGroup.mk (FreeAbelianGroup.of Q) := by
  have h : FreeAbelianGroup.of Q - FreeAbelianGroup.of P - FreeAbelianGroup.of (zeroKlrPMod G k ν)
      ∈ GradedKlrModule.exactRelations fun P : G.KlrPMod.{v} k ν => P.obj.obj :=
    AddSubgroup.subset_closure ⟨P, Q, zeroKlrPMod G k ν, f, ⟨0, fun _ _ _ => zero_mem _⟩, hf.1,
      fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩,
      by rw [LinearMap.range_eq_top.2 hf.2, LinearMap.ker_zero], rfl⟩
  have h' := (QuotientAddGroup.eq_zero_iff _).2 h
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, klrK0_zero, sub_zero, sub_eq_zero] at h'
  exact h'.symm

end Classes

section Degenerate

variable {I : Type u} (G : SimpleGraph I) (ν : I →₀ ℕ)

/-- Over the zero ring every hull module is zero. -/
instance subsingleton_hull (m : ℕ) : Subsingleton (G.KlrHull PUnit.{u + 1} m) :=
  Module.subsingleton PUnit.{u + 1} _

/-- Over the zero ring every graded module is zero. -/
theorem subsingleton_carrier (M : G.GradedKlrModule.{v} PUnit.{u + 1} ν) :
    Subsingleton M.carrier :=
  Module.subsingleton PUnit.{u + 1} _

/-- The zero graded module over the zero ring (carrier `PUnit`). -/
def zeroModulePUnit : G.GradedKlrModule.{v} PUnit.{u + 1} ν where
  carrier := PUnit
  grading _ := ⊥
  isInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (fun _ => disjoint_bot_left) (eq_top_iff.2 fun x _ => (Submodule.mem_iSup_of_mem 0
      ((Submodule.mem_bot _).2 (Subsingleton.elim (α := PUnit) x 0))))
  gen_smul_mem _ _ _ _ := (Submodule.mem_bot _).2 (Subsingleton.elim _ _)
  klrUnit_smul _ := Subsingleton.elim _ _

/-- Two morphisms out of a graded module over the zero ring agree. -/
theorem klrMod_hom_ext {M N : G.KlrMod.{v} PUnit.{u + 1} ν} (f g : M ⟶ N) : f = g := by
  have := subsingleton_carrier G ν N.obj
  exact InducedCategory.hom_ext (GradedKlrModule.Hom.ext
    (LinearMap.ext fun _ => Subsingleton.elim _ _))

/-- The zero module in `R(ν)-pmod` over the zero ring. -/
def zeroPMod : G.KlrPMod.{v} PUnit.{u + 1} ν :=
  ⟨⟨zeroModulePUnit G ν, inferInstanceAs (Module.Finite _ PUnit)⟩,
    ⟨fun _ _ _ => ⟨0, klrMod_hom_ext G ν _ _⟩⟩⟩

/-- Over the zero ring no object of `R(ν)-mod` is simple. -/
theorem not_simple (M : G.KlrMod.{v} PUnit.{u + 1} ν) : ¬ Simple M := fun _ =>
  id_nonzero M (klrMod_hom_ext G ν _ _)

/-- Over the zero ring `B′` is empty. -/
instance isEmpty_simpleLabels : IsEmpty (G.KlrSimpleLabels.{v} PUnit.{u + 1}) :=
  ⟨fun b => Quot.inductionOn (motive := fun _ => False) b.2 fun M => not_simple G b.1 M.1 M.2⟩

/-- The (unique) antiinvolution of the zero hull. -/
def zeroAntiinvolution : G.KlrAntiinvolution PUnit.{u + 1} ν :=
  have : Subsingleton (G.KlrHull PUnit.{u + 1} ν.degree)ᵐᵒᵖ :=
    MulOpposite.unop_injective.subsingleton
  ⟨{ toFun := MulOpposite.op
     map_one' := rfl
     map_mul' := fun _ _ => Subsingleton.elim _ _
     map_zero' := rfl
     map_add' := fun _ _ => rfl },
    fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun _ => rfl,
    fun _ _ h => h, fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

end Degenerate

/-- `P_b → S_b` over the zero ring at the empty graph: `B′` is empty, so every field is vacuous.
Degenerate; not KL's basis `{[P_b]}`.
Catalogue: qt-con-basis-p-b-of-a-f-from-indecomposable-projectives. -/
def projectiveBasisDegenerate :
    (⊥ : SimpleGraph PEmpty.{u + 1}).KlrProjectiveBasis.{u, v} PUnit.{u + 1}
      (zeroAntiinvolution ⊥) where
  simple b := isEmptyElim b
  proj b := isEmptyElim b
  cover b := isEmptyElim b
  isBalancedCover b := isEmptyElim b
  label b := isEmptyElim b

end KLR.Categorification.Sanity

namespace KLR.Categorification.Sanity

section ValueFacts

attribute [local instance] ModuleCat.algebraModule

/-- `(ℚ ⊠ -)(ℚ) = ℚ ⊗_ℚ ℚ ≠ 0`: the functor's value on the explicit pair `(ℚ, ℚ)` is not the
zero module (so, by `map 𝟙 = 𝟙`, its `map` is not the zero map there either).
Catalogue: qt-con-divided-power-induction-functors-f-i-a-and-f-theta. -/
theorem externalTensorRight_obj_rat_nontrivial :
    Nontrivial ((ModuleCat.externalTensorRight ℚ (ModuleCat.of ℚ ℚ)).obj (ModuleCat.of ℚ ℚ)) :=
  haveI : Nontrivial (ModuleCat.of ℚ ℚ) := inferInstanceAs (Nontrivial ℚ)
  externalTensorLeft_obj_nontrivial ℚ (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)

/-- On `projectiveBasisDegenerate` (empty `B′`, the only basis built here) the family `[P_b]`
is the zero family: the true value coincides with the zero junk value.
Catalogue: qt-con-basis-p-b-of-a-f-from-indecomposable-projectives. -/
theorem classes_projectiveBasisDegenerate :
    KlrProjectiveBasis.classes (projectiveBasisDegenerate.{u, v}) = 0 :=
  funext fun b => isEmptyElim b

/-- `[0] = 0` in `K₀(R(ν))` over the zero ring. -/
theorem klrK0_zeroPMod {I : Type u} (G : SimpleGraph I) (ν : I →₀ ℕ) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of (zeroPMod.{u, v} G ν)) :
      G.KlrK0.{v} PUnit.{u + 1} ν) = 0 := by
  have h : FreeAbelianGroup.of (zeroPMod.{u, v} G ν) - FreeAbelianGroup.of (zeroPMod G ν) -
      FreeAbelianGroup.of (zeroPMod G ν) ∈
        GradedKlrModule.exactRelations fun P : G.KlrPMod.{v} PUnit.{u + 1} ν => P.obj.obj :=
    AddSubgroup.subset_closure ⟨_, _, _, ⟨0, fun _ _ _ => zero_mem _⟩,
      ⟨0, fun _ _ _ => zero_mem _⟩, fun x y _ => Subsingleton.elim (α := PUnit) x y,
      fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩,
      by ext x; exact ⟨fun _ => LinearMap.mem_ker.2 (Subsingleton.elim (α := PUnit) _ _),
        fun _ => ⟨0, Subsingleton.elim (α := PUnit) _ _⟩⟩, rfl⟩
  rw [sub_self, zero_sub] at h
  exact (QuotientAddGroup.eq_zero_iff _).2 (neg_mem_iff.1 h)

end ValueFacts

end KLR.Categorification.Sanity
