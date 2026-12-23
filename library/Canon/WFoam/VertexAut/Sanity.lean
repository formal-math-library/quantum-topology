import Canon.WFoam.VertexAut
import Canon.WFoam.ArrowAlgebra.Sanity
import Canon.KashiwaraVergne.TAut.Sanity
import Canon.Lemmas.KashiwaraVergne.TauTuple
import Canon.Lemmas.RingTheory.GradedCompletionSum
import Canon.Lemmas.WFoam.Structure.ArrowsTo
import Canon.Lemmas.WFoam.Structure.VertexAutUnique
import Canon.Lemmas.WFoam.Translate.CompatibleEquations

/-!
# Tests for the tangential automorphism attached to a vertex value

Every product `e^b e^{uD}` of wheels and trees has the tangential automorphism `e^{D^{21}}`,
and the relation says no more than that: `F = e^L` is attached to `V` exactly when
`V = e^b e^{uD}` with `L = D^{21}`, or, in the group `TAut_2`, with `e^L = e^{D^{21}}`. A
product of wheels alone has the identity, and the exponential of the arrow from strand one
to strand two has the automorphism `R = exp (y, 0)`, with `R(x) = e^{-y} x e^{y}` and
`R(y) = y`. The term of degree zero of `V` is `1`, so zero has no tangential automorphism.
The term of degree one of `V` is read off `F`: the arrow from strand two to strand one has
the coefficient of `y x` in `F(y)`, and the arrow from strand one to strand two that of
`x y` in `F(x)`. So the exchange of the two strands is seen in degree one.

The derivation is unique, so `e^b e^{uD}` has the automorphism `e^{D^{21}}` and no other. In
degree two, for `D = ([x, y], 0)`, the value `V = e^{uD}` is computed as an explicit difference
of two trees with their heads above their tails, and its only derivation is `(0, [y, x])`.
The other normal forms `e^{uD} e^b`, `e^{b + uD}` and `e^{lD}` have the same automorphism,
because they differ from `e^{uD}` by wheels, although `lD` is another element. Finally, as
on the source's page, conjugation by `V` acts on the arrows to a third strand by `F`.
-/

namespace WFoamB

namespace VertexAutSanity

open StrandDiagram

variable {K : Type*} [Field K] [CharZero K]

/-! ### Products of wheels and trees -/

omit [CharZero K] in
/-- The derivation `D^{21}` is a tangential derivation. -/
theorem ins_swap_mem_tder (D : KV.tder K 2) :
    KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2)) ∈ KV.tder K 2 :=
  KV.ins_mem_tder _ D.2

/-- Every product `e^b e^{uD}` of wheels and trees has the tangential automorphism
`e^{D^{21}}`. -/
theorem isVertexTangentialAut_exp_mul_exp (b : KV.tr K (Fin 2)) (D : KV.tder K 2) :
    IsVertexTangentialAut
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b) *
        GradedCompletion.exp (ArrowAlgebra.upper D 0))
      ⟨KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2)), ins_swap_mem_tder D⟩ :=
  ⟨b, D, rfl, rfl⟩

/-- `F = e^L` is attached to `V` exactly when `V = e^b e^{uD}` with `L = D^{21}`: the
exponential is injective on the tangential derivations. -/
theorem isVertexTangentialAut_iff (V : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (L : KV.tder K 2) :
    IsVertexTangentialAut V L ↔ ∃ (b : KV.tr K (Fin 2)) (D : KV.tder K 2),
      V = GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b) *
        GradedCompletion.exp (ArrowAlgebra.upper D 0) ∧
      (L : Fin 2 → KV.Ass K (Fin 2)) =
        KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2)) := by
  constructor
  · rintro ⟨b, D, hV, hF⟩
    exact ⟨b, D, hV, KV.tanExp_injOn_tder L.2 (ins_swap_mem_tder D) hF⟩
  · rintro ⟨b, D, hV, hL⟩
    exact ⟨b, D, hV, by rw [hL]⟩

/-- The element `e^L` of the group `TAut_2`, for a tangential derivation `L` in `tder_2`:
the restriction to the Lie series of the exponential of the derivation. -/
noncomputable def expTAut (L : KV.tder K 2) : KV.TAut K 2 :=
  ⟨MulOpposite.op (KV.TAutSanity.expAut L.2), KV.TAutSanity.op_expAut_mem_TAut L.2⟩

/-- **The element of `TAut_2`.** `F = e^L` is attached to `V` exactly when `V = e^b e^{uD}`
and, in the group `TAut_2` of automorphisms of `lie_2`, the element `e^L` is the element
`e^{D^{21}}`. -/
theorem isVertexTangentialAut_iff_expTAut (V : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (L : KV.tder K 2) :
    IsVertexTangentialAut V L ↔ ∃ (b : KV.tr K (Fin 2)) (D : KV.tder K 2),
      V = GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b) *
        GradedCompletion.exp (ArrowAlgebra.upper D 0) ∧
      expTAut L = expTAut ⟨KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2)),
        ins_swap_mem_tder D⟩ := by
  constructor
  · rintro ⟨b, D, hV, hF⟩
    refine ⟨b, D, hV, ?_⟩
    apply Subtype.ext
    apply MulOpposite.unop_injective
    exact LinearEquiv.ext fun f => Subtype.ext (LinearMap.congr_fun hF (f : KV.Ass K (Fin 2)))
  · rintro ⟨b, D, hV, hF⟩
    refine ⟨b, D, hV, ?_⟩
    refine KV.Ass.IsFilteredAlgHom.ext_gen (KV.isFilteredAlgHom_tanExp _)
      (KV.isFilteredAlgHom_tanExp _) fun x => ?_
    have h := congrArg (fun G : KV.TAut K 2 =>
      ((G : (KV.lie K (Fin 2) ≃ₗ[K] KV.lie K (Fin 2))ᵐᵒᵖ).unop
        ⟨KV.Ass.gen x, KV.gen_mem_lie x⟩ : KV.Ass K (Fin 2))) hF
    exact h

/-! ### Wheels alone -/

omit [CharZero K] in
/-- The zero derivation has no trees. -/
theorem upper_zero : ArrowAlgebra.upper (0 : KV.tder K 2) 0 = 0 := by
  have h := ArrowAlgebraSanity.upper_add_smul K 1 (0 : KV.tder K 2) 0 0 0
  rw [one_smul, one_smul, one_smul, add_zero, add_zero] at h
  exact left_eq_add.1 h

/-- A product of wheels alone, `V = e^b`, has the identity `e^0` as its tangential
automorphism; so has `V = 1`. -/
theorem isVertexTangentialAut_wheels (b : KV.tr K (Fin 2)) :
    IsVertexTangentialAut (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b)) 0 ∧
      IsVertexTangentialAut (1 : GradedCompletion (ArrowAlgebra.degreePart K 2)) 0 ∧
      KV.tanExp (((0 : KV.tder K 2) : Fin 2 → KV.Ass K (Fin 2))) = 1 := by
  have hs : KV.ins ![some 1, some 0] ((0 : KV.tder K 2) : Fin 2 → KV.Ass K (Fin 2)) = 0 := by
    funext i
    fin_cases i
    · exact (KV.ins_apply_of_eq_some (K := K) 0 (s := ![some 1, some 0]) (i := 0) (l := 1)
        rfl).trans (map_zero _)
    · exact (KV.ins_apply_of_eq_some (K := K) 0 (s := ![some 1, some 0]) (i := 1) (l := 0)
        rfl).trans (map_zero _)
  have key : ∀ c : KV.tr K (Fin 2),
      IsVertexTangentialAut (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr c)) 0 := fun c =>
    ⟨c, 0, by rw [ArrowAlgebra.wheelSum_mk, upper_zero, GradedCompletion.exp_zero, mul_one],
      by rw [hs]; rfl⟩
  refine ⟨key b, ?_, KV.tanExp_zero⟩
  have h := key 0
  rwa [map_zero, GradedCompletion.exp_zero] at h

/-! ### The exponential of one arrow -/

omit [CharZero K] in
/-- The tuple `(0, x)`, the derivation `y ↦ [y, x]`, is a tangential derivation. -/
theorem zero_gen_mem_tder : (![0, KV.Ass.gen 0] : Fin 2 → KV.Ass K (Fin 2)) ∈ KV.tder K 2 := by
  refine KV.mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨(KV.lie K (Fin 2)).zero_mem', by simp⟩
  · exact ⟨KV.gen_mem_lie 0, by simp [KV.Ass.coeff_gen]⟩

omit [CharZero K] in
/-- The trees of the derivation `(0, x)` are the single arrow from strand one to strand
two. -/
theorem upper_zero_gen :
    ArrowAlgebra.upper (⟨![0, KV.Ass.gen 0], zero_gen_mem_tder⟩ : KV.tder K 2) 0 =
      GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.homogeneous K 1 (arrow 0 1)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [ArrowAlgebraSanity.upper_tder, GradedCompletion.component_mk,
    GradedCompletion.component_ofHomogeneous]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_smul,
    Finset.sum_const_zero, zero_add]
  by_cases hd : d = 1
  · subst hd
    have t10 : tree (1 : Fin 2) [0] = arrow 0 1 := by decide
    rw [if_pos rfl, ArrowAlgebraSanity.sum_fun_one]
    simp [KV.Ass.coeff_gen, t10]
  · rw [if_neg hd]
    have h0 : ∀ w : Fin d → Fin 2,
        KV.Ass.coeff (List.ofFn w) (KV.Ass.gen 0 : KV.Ass K (Fin 2)) = 0 := by
      intro w
      rw [KV.Ass.coeff_gen, if_neg]
      intro h
      have h2 := congrArg List.length h
      rw [List.length_ofFn, List.length_singleton] at h2
      exact hd h2
    simp only [h0, zero_smul, Finset.sum_const_zero, Submodule.coe_zero]

omit [CharZero K] in
/-- The exchange of the strands sends the derivation `(0, x)` to the derivation `(y, 0)`. -/
theorem ins_swap_zero_gen :
    KV.ins ![some 1, some 0] (![0, KV.Ass.gen 0] : Fin 2 → KV.Ass K (Fin 2)) =
      ![KV.Ass.gen 1, 0] := by
  have hg : KV.Ass.subst (KV.strandSum K ![some (1 : Fin 2), some 0])
      (KV.Ass.gen 0 : KV.Ass K (Fin 2)) = KV.Ass.gen 1 := by
    rw [KV.Ass.subst_gen_of_coeff_nil (KV.coeff_nil_strandSum _ _)]
    unfold KV.strandSum
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp
  funext i
  fin_cases i
  · exact (KV.ins_apply_of_eq_some (K := K) _ (s := ![some 1, some 0]) (i := 0) (l := 1)
      rfl).trans hg
  · exact (KV.ins_apply_of_eq_some (K := K) _ (s := ![some 1, some 0]) (i := 1) (l := 0)
      rfl).trans (map_zero _)

/-- **The exponential of one arrow.** The exponential `V = e^{a₁₂}` of the arrow from
strand one to strand two, the value `e^{uD}` for `D = (0, x)`, has the tangential
automorphism `R = exp (y, 0)`, which sends `x` to `e^{-y} x e^{y}` and fixes `y`. -/
theorem isVertexTangentialAut_arrow :
    IsVertexTangentialAut
        (GradedCompletion.exp (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (arrow 0 1))))
        ⟨![KV.Ass.gen 1, 0], KV.gen_one_zero_mem_tder⟩ ∧
      KV.tanExp (![KV.Ass.gen 1, 0] : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 0) =
        GradedCompletion.exp (-KV.Ass.gen 1) * KV.Ass.gen 0 *
          GradedCompletion.exp (KV.Ass.gen 1) ∧
      KV.tanExp (![KV.Ass.gen 1, 0] : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 1) =
        KV.Ass.gen 1 := by
  refine ⟨⟨0, ⟨![0, KV.Ass.gen 0], zero_gen_mem_tder⟩, ?_, ?_⟩, KV.tanExp_r_gen_zero,
    KV.tanExp_apply_of_tupleDer_eq_zero _ (by simp [KV.tupleDer_gen])⟩
  · rw [ArrowAlgebra.wheelSum_mk, map_zero, GradedCompletion.exp_zero, one_mul, upper_zero_gen]
  · rw [ins_swap_zero_gen]

/-! ### The terms of degree zero and one -/

/-- The term of degree zero of a value `V` with a tangential automorphism is `1`. -/
theorem component_zero_eq {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    {L : KV.tder K 2} (h : IsVertexTangentialAut V L) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 0 V = 1 := by
  obtain ⟨b, D, rfl, -⟩ := h
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_exp,
    GradedCompletion.component_zero_exp, mul_one]

omit [CharZero K] in
/-- The algebra of arrow diagrams on two strands is not the zero ring. -/
theorem one_ne_zero_arrowAlgebra : (1 : ArrowAlgebra K 2) ≠ 0 := by
  obtain ⟨φ, -⟩ := ArrowAlgebraSanity.exists_tailHom K (0 : Fin 2)
  intro h
  have h1 := congrArg φ h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- Zero has no tangential automorphism: it is not a product of exponentials. -/
theorem not_isVertexTangentialAut_zero (L : KV.tder K 2) : ¬ IsVertexTangentialAut 0 L := by
  intro h
  have h1 := component_zero_eq h
  rw [map_zero] at h1
  exact one_ne_zero_arrowAlgebra h1.symm

omit [CharZero K] in
/-- The coefficient of `x y` in `e^a (x)` is the coefficient of `y` in `a₁`, and the
coefficient of `y x` in `e^a (y)` is the coefficient of `x` in `a₂`, for every tuple
`a = (a₁, a₂)` of series. -/
theorem coeff_tanExp_gen (a : Fin 2 → KV.Ass K (Fin 2)) :
    KV.Ass.coeff [0, 1] (KV.tanExp a (KV.Ass.gen 0)) = KV.Ass.coeff [1] (a 0) ∧
      KV.Ass.coeff [1, 0] (KV.tanExp a (KV.Ass.gen 1)) = KV.Ass.coeff [0] (a 1) := by
  have h2 : ∀ (i : Fin 2) (w : List (Fin 2)), w.length = 2 →
      KV.Ass.coeff w ((KV.tupleDer a ^ 2) (KV.Ass.gen i)) = 0 := by
    intro i w hw
    have h := KV.tupleDer_pow_mem_degreeGE a 2 (KV.Ass.gen_mem_degreeGE_one (K := K) i)
    exact KV.Ass.mem_degreeGE_iff_coeff.mp h w (by omega)
  constructor
  · rw [KV.coeff_tanExp]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      h2 0 [0, 1] rfl, pow_zero, pow_one, Module.End.one_apply, KV.tupleDer_gen, map_sub,
      KV.Ass.coeff_gen_mul, KV.Ass.coeff_mul_gen, KV.Ass.coeff_gen]
    simp
  · rw [KV.coeff_tanExp]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      h2 1 [1, 0] rfl, pow_zero, pow_one, Module.End.one_apply, KV.tupleDer_gen, map_sub,
      KV.Ass.coeff_gen_mul, KV.Ass.coeff_mul_gen, KV.Ass.coeff_gen]
    simp

omit [CharZero K] in
/-- The coefficients of the letters in `D^{21}`: the coefficient of `y` in its first series
is the coefficient of `x` in the second series of `D`, and conversely. -/
theorem coeff_ins_swap (a : Fin 2 → KV.Ass K (Fin 2)) :
    KV.Ass.coeff [1] (KV.ins ![some 1, some 0] a 0) = KV.Ass.coeff [0] (a 1) ∧
      KV.Ass.coeff [0] (KV.ins ![some 1, some 0] a 1) = KV.Ass.coeff [1] (a 0) := by
  constructor
  · rw [KV.ins_apply_of_eq_some a (s := ![some 1, some 0]) (i := 0) (l := 1) rfl,
      KV.Ass.coeff_subst_strandSum, if_pos (by decide)]
    rfl
  · rw [KV.ins_apply_of_eq_some a (s := ![some 1, some 0]) (i := 1) (l := 0) rfl,
      KV.Ass.coeff_subst_strandSum, if_pos (by decide)]
    rfl

/-- The term of degree one of `e^b e^{uD}`: the wheels contribute nothing, and the trees of
`D = (a₁, a₂)` give the arrow from strand two to strand one with the coefficient of `y` in
`a₁` and the arrow from strand one to strand two with the coefficient of `x` in `a₂`. -/
theorem component_one_exp_mul_exp (b : KV.tr K (Fin 2)) (D : KV.tder K 2) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
        (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b) *
          GradedCompletion.exp (ArrowAlgebra.upper D 0)) =
      KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 0) • ArrowAlgebra.of K (arrow 1 0) +
        KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 1) • ArrowAlgebra.of K (arrow 0 1) := by
  have ha : Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} := rfl
  rw [GradedCompletion.component_mul, ha, Finset.sum_pair (by decide),
    GradedCompletion.component_zero_exp, GradedCompletion.component_zero_exp,
    GradedCompletion.component_one_exp, GradedCompletion.component_one_exp,
    ArrowAlgebraSanity.wheelSum_component_one_eq_zero K b,
    ArrowAlgebraSanity.upper_component_one K D, one_mul, zero_mul, add_zero]

/-- **The term of degree one of `V`, read off `F`.** If `F = e^L` is attached to `V`, then
in the term of degree one of `V` the arrow from strand two to strand one has the coefficient
of `y x` in `F(y)`, and the arrow from strand one to strand two has the coefficient of `x y`
in `F(x)`. -/
theorem component_one_eq {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    {L : KV.tder K 2} (h : IsVertexTangentialAut V L) :
    GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V =
      KV.Ass.coeff [1, 0] (KV.tanExp (L : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 1)) •
          ArrowAlgebra.of K (arrow 1 0) +
        KV.Ass.coeff [0, 1] (KV.tanExp (L : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 0)) •
          ArrowAlgebra.of K (arrow 0 1) := by
  obtain ⟨b, D, rfl, hF⟩ := h
  rw [hF, (coeff_tanExp_gen _).1, (coeff_tanExp_gen _).2, (coeff_ins_swap _).1,
    (coeff_ins_swap _).2, ArrowAlgebra.wheelSum_mk, component_one_exp_mul_exp]

/-! ### The exchange of the strands -/

omit [CharZero K] in
/-- The two arrows between two strands are told apart by linear functionals on the algebra
of arrow diagrams: one functional is `1` on the arrow from strand two to strand one and `0`
on the arrow from strand one to strand two, and one is `0` and `1` on them. -/
theorem exists_functional_arrow :
    ∃ ψ₁ ψ₂ : ArrowAlgebra K 2 →ₗ[K] K,
      (ψ₁ (ArrowAlgebra.of K (arrow 1 0)) = 1 ∧ ψ₁ (ArrowAlgebra.of K (arrow 0 1)) = 0) ∧
        ψ₂ (ArrowAlgebra.of K (arrow 1 0)) = 0 ∧ ψ₂ (ArrowAlgebra.of K (arrow 0 1)) = 1 := by
  obtain ⟨φ, hφ⟩ := ArrowAlgebraSanity.exists_tailHom K (0 : Fin 2)
  have h10 : ArrowAlgebraSanity.tailCount (0 : Fin 2) (arrow (1 : Fin 2) 0).1 = 0 := by decide
  have h01 : ArrowAlgebraSanity.tailCount (0 : Fin 2) (arrow (0 : Fin 2) 1).1 = 1 := by decide
  refine ⟨Polynomial.lcoeff K 0 ∘ₗ φ.toLinearMap, Polynomial.lcoeff K 1 ∘ₗ φ.toLinearMap, ?_⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hφ, h10, h01, pow_zero, pow_one,
    Polynomial.lcoeff_apply, Polynomial.coeff_X_zero, Polynomial.coeff_X_one,
    Polynomial.coeff_one]
  simp

/-- **The exchange of the strands is seen in degree one.** There is a linear functional on
the arrow diagrams, with the value `1` on the arrow from strand two to strand one and `0` on
the arrow from strand one to strand two, whose value on the term of degree one of `V` is the
coefficient of `y x` in `F(y)`, whenever `F = e^L` is attached to `V`. -/
theorem exists_functional_coeff_gen_one :
    ∃ ψ : ArrowAlgebra K 2 →ₗ[K] K,
      ψ (ArrowAlgebra.of K (arrow 1 0)) = 1 ∧ ψ (ArrowAlgebra.of K (arrow 0 1)) = 0 ∧
        ∀ (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) (L : KV.tder K 2),
          IsVertexTangentialAut V L →
            ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V) =
              KV.Ass.coeff [1, 0]
                (KV.tanExp (L : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 1)) := by
  obtain ⟨ψ₁, -, ⟨h1, h2⟩, -⟩ := exists_functional_arrow (K := K)
  refine ⟨ψ₁, h1, h2, fun V L h => ?_⟩
  rw [component_one_eq h, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, add_zero]

/-- There is a linear functional on the arrow diagrams, with the value `0` on the arrow from
strand two to strand one and `1` on the arrow from strand one to strand two, whose value on
the term of degree one of `V` is the coefficient of `x y` in `F(x)`, whenever `F = e^L` is
attached to `V`. -/
theorem exists_functional_coeff_gen_zero :
    ∃ ψ : ArrowAlgebra K 2 →ₗ[K] K,
      ψ (ArrowAlgebra.of K (arrow 1 0)) = 0 ∧ ψ (ArrowAlgebra.of K (arrow 0 1)) = 1 ∧
        ∀ (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) (L : KV.tder K 2),
          IsVertexTangentialAut V L →
            ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V) =
              KV.Ass.coeff [0, 1]
                (KV.tanExp (L : Fin 2 → KV.Ass K (Fin 2)) (KV.Ass.gen 0)) := by
  obtain ⟨-, ψ₂, -, h1, h2⟩ := exists_functional_arrow (K := K)
  refine ⟨ψ₂, h1, h2, fun V L h => ?_⟩
  rw [component_one_eq h, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, zero_add]

/-- **The term of degree one of `L` is determined by `V`**: if `e^L` and `e^{L'}` are both
attached to `V`, then `L` and `L'` have the same coefficient of `y` in their first series
and the same coefficient of `x` in their second series, so `e^L` and `e^{L'}` agree on `x`
and on `y` up to terms of degree three. -/
theorem coeff_eq_of_isVertexTangentialAut {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    {L L' : KV.tder K 2} (h : IsVertexTangentialAut V L) (h' : IsVertexTangentialAut V L') :
    KV.Ass.coeff [1] ((L : Fin 2 → KV.Ass K (Fin 2)) 0) =
        KV.Ass.coeff [1] ((L' : Fin 2 → KV.Ass K (Fin 2)) 0) ∧
      KV.Ass.coeff [0] ((L : Fin 2 → KV.Ass K (Fin 2)) 1) =
        KV.Ass.coeff [0] ((L' : Fin 2 → KV.Ass K (Fin 2)) 1) := by
  obtain ⟨ψ₁, -, -, hψ₁⟩ := exists_functional_coeff_gen_one (K := K)
  obtain ⟨ψ₀, -, -, hψ₀⟩ := exists_functional_coeff_gen_zero (K := K)
  refine ⟨?_, ?_⟩
  · rw [← (coeff_tanExp_gen _).1, ← (coeff_tanExp_gen _).1, ← hψ₀ V L h, ← hψ₀ V L' h']
  · rw [← (coeff_tanExp_gen _).2, ← (coeff_tanExp_gen _).2, ← hψ₁ V L h, ← hψ₁ V L' h']

/-- The identity `e^0` is not the tangential automorphism of the exponential of the arrow
from strand two to strand one, and no tangential automorphism is attached to the
exponentials of both arrows between the two strands. -/
theorem not_isVertexTangentialAut_arrow :
    ¬ IsVertexTangentialAut
        (GradedCompletion.exp (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (arrow 1 0)))) 0 ∧
      ∀ L : KV.tder K 2,
        ¬ (IsVertexTangentialAut
            (GradedCompletion.exp (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
              (ArrowAlgebra.homogeneous K 1 (arrow 1 0)))) L ∧
          IsVertexTangentialAut
            (GradedCompletion.exp (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
              (ArrowAlgebra.homogeneous K 1 (arrow 0 1)))) L) := by
  obtain ⟨ψ, h1, h2, hψ⟩ := exists_functional_coeff_gen_one (K := K)
  have hc : ∀ i j : Fin 2, (arrow i j).degree = 1 := by decide
  have hV : ∀ i j : Fin 2,
      GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
        (GradedCompletion.exp (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (arrow i j)))) = ArrowAlgebra.of K (arrow i j) := by
    intro i j
    rw [GradedCompletion.component_one_exp, GradedCompletion.component_ofHomogeneous_self,
      ArrowAlgebraSanity.homogeneous_eq K _ (hc i j)]
  constructor
  · intro h
    have h3 := hψ _ _ h
    rw [hV, h1, (coeff_tanExp_gen _).2] at h3
    exact one_ne_zero (h3.trans (map_zero _))
  · rintro L ⟨ha, hb⟩
    have h3 := hψ _ _ ha
    have h4 := hψ _ _ hb
    rw [hV, h1] at h3
    rw [hV, h2, ← h3] at h4
    exact one_ne_zero h4.symm

/-! ### The derivation is unique -/

/-- **The derivation is unique.** The only derivation attached to `e^b e^{uD}` is `D^{21}`. -/
theorem isVertexTangentialAut_exp_mul_exp_iff (b : KV.tr K (Fin 2)) (D L : KV.tder K 2) :
    IsVertexTangentialAut
        (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b) *
          GradedCompletion.exp (ArrowAlgebra.upper D 0)) L ↔
      (L : Fin 2 → KV.Ass K (Fin 2)) =
        KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2)) := by
  constructor
  · intro h
    exact congrArg Subtype.val
      (StrandWords.isVertexTangentialAut_unique h (isVertexTangentialAut_exp_mul_exp b D))
  · intro h
    exact ⟨b, D, rfl, by rw [h]⟩

/-! ### A value in degree two -/

omit [CharZero K] in
/-- The exchange of the strands sends `([x, y], 0)` to `(0, [y, x])`. -/
theorem ins_swap_bracket :
    KV.ins ![some 1, some 0]
        (![KV.Ass.gen 0 * KV.Ass.gen 1 - KV.Ass.gen 1 * KV.Ass.gen 0, 0] :
          Fin 2 → KV.Ass K (Fin 2)) =
      ![0, KV.Ass.gen 1 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 1] := by
  have hg : ∀ l : Fin 2, KV.strandSum K ![some (1 : Fin 2), some 0] l =
      KV.Ass.gen (![1, 0] l) := by
    intro l
    unfold KV.strandSum
    rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases l <;> simp
  funext i
  fin_cases i
  · exact (KV.ins_apply_of_eq_some (K := K) _ (s := ![some 1, some 0]) (i := 0) (l := 1)
      rfl).trans (map_zero _)
  · refine (KV.ins_apply_of_eq_some (K := K) _ (s := ![some 1, some 0]) (i := 1) (l := 0)
      rfl).trans ?_
    simp [map_sub, KV.Ass.subst_mul, KV.Ass.subst_gen_of_coeff_nil (KV.coeff_nil_strandSum _ _),
      hg]

/-- **The value in degree two.** For `D = ([x, y], 0)` the element `V = e^{uD}` has in degree
two the difference of the trees of `x y` and `y x` on strand one, heads above tails, and the
derivation attached to it is `(0, [y, x])` and no other. In particular `D` itself and
`(0, [x, y])` are not attached to it. -/
theorem isVertexTangentialAut_bracket :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 2
        (GradedCompletion.exp (ArrowAlgebra.upper
          (⟨_, ArrowAlgebraSanity.bracket_mem_tder K⟩ : KV.tder K 2) 0)) : ArrowAlgebra K 2) =
      ArrowAlgebra.of K (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1], [Sum.inl 1]]) -
        ArrowAlgebra.of K (ofWord ![[Sum.inl 1, Sum.inr 0, Sum.inr 1], [Sum.inl 0]]) ∧
    ∀ L : KV.tder K 2,
      IsVertexTangentialAut (GradedCompletion.exp (ArrowAlgebra.upper
          (⟨_, ArrowAlgebraSanity.bracket_mem_tder K⟩ : KV.tder K 2) 0)) L ↔
        (L : Fin 2 → KV.Ass K (Fin 2)) =
          ![0, KV.Ass.gen 1 * KV.Ass.gen 0 - KV.Ass.gen 0 * KV.Ass.gen 1] := by
  refine ⟨?_, fun L => ?_⟩
  · rw [GradedCompletion.component_two_exp (GradedCompletion.mem_degreeGE.1
        (StrandWords.upper_mem_degreeGE_one _ _) 0 Nat.one_pos),
      ArrowAlgebraSanity.upper_component_one K]
    rw [(ArrowAlgebraSanity.upper_two_bracket K _ rfl rfl).2.2]
    simp [KV.Ass.coeff_gen_mul, KV.Ass.coeff_gen]
  · have h := isVertexTangentialAut_exp_mul_exp_iff 0
      (⟨_, ArrowAlgebraSanity.bracket_mem_tder K⟩ : KV.tder K 2) L
    rw [map_zero, GradedCompletion.exp_zero, one_mul, ins_swap_bracket] at h
    exact h

/-! ### The other normal forms -/

/-- Two exponentials are intertwined by an element that intertwines their exponents. -/
theorem mul_exp_eq_exp_mul {u x y : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    (hx : GradedCompletion.component (ArrowAlgebra.degreePart K 2) 0 x = 0)
    (hy : GradedCompletion.component (ArrowAlgebra.degreePart K 2) 0 y = 0)
    (h : u * x = y * u) : u * GradedCompletion.exp x = GradedCompletion.exp y * u := by
  have hpow : ∀ n : ℕ, u * x ^ n = y ^ n * u := fun n => SemiconjBy.pow_right h n
  have h0 : ∀ z : GradedCompletion (ArrowAlgebra.degreePart K 2),
      z ∈ GradedCompletion.degreeGE (ArrowAlgebra.degreePart K 2) 0 := fun z =>
    GradedCompletion.mem_degreeGE.2 fun d hd => absurd hd (Nat.not_lt_zero d)
  refine GradedCompletion.eq_of_forall_sub_mem_degreeGE fun N => ?_
  have e1 := GradedCompletion.mul_mem_degreeGE (h0 u)
    (GradedCompletion.exp_sub_sum_mem_degreeGE hx N)
  have e2 := GradedCompletion.mul_mem_degreeGE
    (GradedCompletion.exp_sub_sum_mem_degreeGE hy N) (h0 u)
  rw [zero_add, mul_sub, Finset.mul_sum] at e1
  rw [add_zero, sub_mul, Finset.sum_mul] at e2
  simp only [mul_smul_comm, hpow, smul_mul_assoc] at e1 e2
  have e3 := Submodule.sub_mem _ e1 e2
  rw [sub_sub_sub_cancel_right] at e3
  exact GradedCompletion.degreeGE_antitone _ (Nat.le_succ N) e3

omit [CharZero K] in
/-- The series of trees of `D` is `uD`. -/
theorem treeSeries_tder (D : KV.tder K 2) :
    StrandWords.treeSeries (D : Fin 2 → KV.Ass K (Fin 2)) = ArrowAlgebra.upper D 0 := by
  simpa using StrandWords.treeSeries_eq_upper D (0 : Fin 2 → K)

/-- **The other normal forms.** With the wheels above the trees, inside one exponential with
them, or with the trees drawn with their heads below their tails, the same automorphism is
attached: `e^{uD} e^b`, `e^{b + uD}` and `e^{lD}` differ from `e^{uD}` by wheels below it. -/
theorem isVertexTangentialAut_normal_forms (b : KV.tr K (Fin 2)) (D L : KV.tder K 2) :
    (IsVertexTangentialAut
          (GradedCompletion.exp (ArrowAlgebra.upper D 0) *
            GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b)) L ↔
        (L : Fin 2 → KV.Ass K (Fin 2)) =
          KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2))) ∧
      (IsVertexTangentialAut
          (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0)) L ↔
        (L : Fin 2 → KV.Ass K (Fin 2)) =
          KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2))) ∧
      (IsVertexTangentialAut
          (GradedCompletion.exp (StrandWords.lowerSeries (D : Fin 2 → KV.Ass K (Fin 2)))) L ↔
        (L : Fin 2 → KV.Ass K (Fin 2)) =
          KV.ins ![some 1, some 0] (D : Fin 2 → KV.Ass K (Fin 2))) := by
  have hlie : ∀ k, (D : Fin 2 → KV.Ass K (Fin 2)) k ∈ KV.lie K (Fin 2) := fun k =>
    (KV.mem_tder_iff.1 D.2 k).1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, rfl⟩ := KV.tr.mk_surjective b
    have hc : ∀ c : KV.tr K (Fin 2), GradedCompletion.component (ArrowAlgebra.degreePart K 2) 0
        (ArrowAlgebra.wheelsOfTr c) = 0 := fun c =>
      GradedCompletion.mem_degreeGE.1 (StrandWords.wheelSum_mem_degreeGE_one c) 0 Nat.one_pos
    have e := StrandWords.exp_treeSeries_mul_wheelSum hlie f
    rw [treeSeries_tder] at e
    rw [mul_exp_eq_exp_mul (hc _) (hc _) e]
    exact isVertexTangentialAut_exp_mul_exp_iff _ D L
  · obtain ⟨b', hb'⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
    rw [hb']
    exact isVertexTangentialAut_exp_mul_exp_iff _ D L
  · rw [StrandWords.exp_lowerSeries hlie, treeSeries_tder]
    exact isVertexTangentialAut_exp_mul_exp_iff _ D L

/-! ### The action on the arrows to a third strand -/

/-- **`F` records conjugation by `V`.** On three strands, let `φ` evaluate a series at the
arrows to the third strand, `x` at the arrow from strand two and `y` at the arrow from strand
one. If `F = e^L` is attached to `V`, then `V φ(g) = φ(F g) V`. -/
theorem placeSeries_mul_evalGen {V : GradedCompletion (ArrowAlgebra.degreePart K 2)}
    {L : KV.tder K 2} (h : IsVertexTangentialAut V L) (g : KV.Ass K (Fin 2)) :
    ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V *
        KV.Ass.evalGen (fun i : Fin 2 => StrandWords.arrowsTo K (![1, 0] i)) g =
      KV.Ass.evalGen (fun i : Fin 2 => StrandWords.arrowsTo K (![1, 0] i))
          (KV.tanExp (L : Fin 2 → KV.Ass K (Fin 2)) g) *
        ArrowAlgebra.placeSeries K Fin.castSucc (Fin.castSucc_injective 2) V := by
  obtain ⟨b, D, rfl, hF⟩ := h
  have hs : ∀ f : KV.Ass K (Fin 2),
      KV.Ass.evalGen (fun i : Fin 2 => StrandWords.arrowsTo K (![1, 0] i)) f =
        KV.Ass.evalGen (StrandWords.arrowsTo K)
          (KV.Ass.subst (![KV.Ass.gen 1, KV.Ass.gen 0] : Fin 2 → KV.Ass K (Fin 2)) f) := by
    intro f
    rw [← StrandWords.evalGen_subst_gen_comp]
    congr 3
    funext i
    fin_cases i <;> rfl
  rw [hs, hs, hF, KV.tanExp_ins_swap, Module.End.mul_apply, Module.End.mul_apply,
    KV.subst_swap_subst_swap, ← treeSeries_tder]
  exact StrandWords.placeSeries_vertex_mul_evalGen
    (fun k => (KV.mem_tder_iff.1 D.2 k).1) b _

end VertexAutSanity

end WFoamB
