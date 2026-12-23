import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Assembly
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.CrossingRelation
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.HomotopyInvariance
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Degree
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The mod two degree of a framed link

The degree of a link is the product of the classes of its components in the largest quotient of
exponent two of the fundamental group. The trace for the diagonal representation in the group
algebra of that quotient shows that the degree is kept by Kauffman triples and trivial circles.
Conversely a function of links kept by isotopies, Kauffman triples and trivial circles only depends
on the degree: it gives a linear map on the skein module at `A = -1`, which is the ring of
characters, and the identity for a product of two traces lets two components be replaced by one.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff MatrixGroups

namespace Canon.Skein

open CharacterVariety

/-- The largest quotient of exponent two of a group. -/
abbrev SquareQuotient (G : Type*) [Group G] :=
  Abelianization G ⧸ (powMonoidHom 2 : Abelianization G →* Abelianization G).range

/-- The projection to the largest quotient of exponent two. -/
def squareClass {G : Type*} [Group G] : G →* SquareQuotient G :=
  (QuotientGroup.mk' _).comp Abelianization.of

lemma squareClass_surjective {G : Type*} [Group G] :
    Function.Surjective (squareClass : G → SquareQuotient G) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

lemma squareQuotient_mul_self {G : Type*} [Group G] (a : SquareQuotient G) : a * a = 1 := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ a
  rw [← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 ⟨b, pow_two b⟩

/-- A subgroup that contains every square contains the kernel of the projection. -/
lemma squareClass_ker_le {G : Type*} [Group G] {N : Subgroup G} (h : ∀ g, g * g ∈ N) :
    (squareClass : G →* SquareQuotient G).ker ≤ N := by
  intro g hg
  obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 hg)
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (commutator G) a
  have hcomm : commutator G ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [commutatorElement_def, show x * y * x⁻¹ * y⁻¹ =
      x * x * (x⁻¹ * y * (x⁻¹ * y)) * (y⁻¹ * y⁻¹) by group]
    exact mul_mem (mul_mem (h _) (h _)) (h _)
  have hb : (b * b)⁻¹ * g ∈ commutator G := by
    rw [← QuotientGroup.eq]
    exact (pow_two (Abelianization.of b)).symm.trans ha
  have hmem := mul_mem (h b) (hcomm hb)
  rwa [mul_inv_cancel_left] at hmem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [PathConnectedSpace M] (x₀ : M)

/-- The diagonal representation in the group algebra of the largest quotient of exponent two. -/
def squareRep :
    FundamentalGroup M x₀ →*
      SL(2, MonoidAlgebra ℂ (SquareQuotient (FundamentalGroup M x₀))) where
  toFun g := ⟨Matrix.diagonal fun _ => MonoidAlgebra.of ℂ _ (squareClass g), by
    rw [Matrix.det_diagonal, Fin.prod_univ_two, ← map_mul, squareQuotient_mul_self, map_one]⟩
  map_one' := Subtype.ext (by
    show Matrix.diagonal (fun _ => MonoidAlgebra.of ℂ _ (squareClass 1)) = 1
    rw [map_one, map_one, Matrix.diagonal_one])
  map_mul' g h := Subtype.ext (by
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    simp only [map_mul])

/-- The mod two degree of a link: the product of the classes of its components. -/
def modTwoDegree (L : FramedLink I M) : SquareQuotient (FundamentalGroup M x₀) :=
  ∏ i, squareClass ((exists_loopRepresents_curve L x₀).choose i)

/-- The scalar `(-2)` to the number of components. -/
def componentWeight (L : FramedLink I M) : ℂ := (-2) ^ L.numComponents

omit [PathConnectedSpace M] in
lemma componentWeight_ne_zero (L : FramedLink I M) : componentWeight L ≠ 0 :=
  pow_ne_zero _ (by norm_num)

lemma linkTrace_squareRep_eq_prod (L : FramedLink I M)
    (g : Fin L.numComponents → FundamentalGroup M x₀)
    (hg : ∀ i, LoopRepresents (L.curve i) (g i)) :
    linkTrace (squareRep x₀) L =
      MonoidAlgebra.single (∏ i, squareClass (g i)) (componentWeight L) := by
  have h : ∀ i, -slTrace (squareRep x₀ (g i)) =
      MonoidAlgebra.single (squareClass (g i)) (-2 : ℂ) := fun i => by
    show -Matrix.trace (Matrix.diagonal fun _ : Fin 2 =>
      MonoidAlgebra.of ℂ _ (squareClass (g i))) = _
    rw [Matrix.trace_diagonal, Fin.sum_univ_two, MonoidAlgebra.of_apply,
      ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_neg]
    norm_num
  rw [linkTrace_eq_prod L g hg, Finset.prod_congr rfl fun i _ => h i, componentWeight]
  suffices key : ∀ s : Finset (Fin L.numComponents),
      ∏ i ∈ s, MonoidAlgebra.single (squareClass (g i)) (-2 : ℂ) =
        MonoidAlgebra.single (∏ i ∈ s, squareClass (g i)) ((-2 : ℂ) ^ s.card) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [MonoidAlgebra.one_def]
  | cons i s hi ih =>
    rw [Finset.prod_cons, ih, MonoidAlgebra.single_mul_single, Finset.prod_cons, Finset.card_cons,
      pow_succ']

lemma linkTrace_squareRep (L : FramedLink I M) :
    linkTrace (squareRep x₀) L = MonoidAlgebra.single (modTwoDegree x₀ L) (componentWeight L) :=
  linkTrace_squareRep_eq_prod x₀ L _ (exists_loopRepresents_curve L x₀).choose_spec

variable {x₀}

omit [PathConnectedSpace M] in
lemma single_componentWeight_inj {L : FramedLink I M} {a b : SquareQuotient (FundamentalGroup M x₀)}
    {c : ℂ}
    (h : MonoidAlgebra.single a (componentWeight L) = MonoidAlgebra.single b c) : a = b ∧
        componentWeight L = c :=
  ((Finsupp.single_eq_single_iff _ _ _ _).1 (congrArg MonoidAlgebra.coeff h)).resolve_right
    fun hw => componentWeight_ne_zero L hw.1

lemma modTwoDegree_eq_prod (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀)
    (hg : ∀ i, LoopRepresents (L.curve i) (g i)) : modTwoDegree x₀ L = ∏ i, squareClass (g i) :=
  (single_componentWeight_inj
    ((linkTrace_squareRep x₀ L).symm.trans (linkTrace_squareRep_eq_prod x₀ L g hg))).1

@[simp]
lemma modTwoDegree_empty : modTwoDegree x₀ (FramedLink.emptyLink I M) = 1 :=
  modTwoDegree_eq_prod _ (fun i => i.elim0) fun i => i.elim0

omit [PathConnectedSpace M] in
@[simp]
lemma componentWeight_empty : componentWeight (FramedLink.emptyLink I M) = 1 := pow_zero _

theorem modTwoDegree_of_isIsotopic {L L' : FramedLink I M} (h : L.IsIsotopic L') :
    modTwoDegree x₀ L = modTwoDegree x₀ L' ∧ componentWeight L = componentWeight L' := by
  induction h with
  | rel L L' h =>
    exact single_componentWeight_inj (by
      rw [← linkTrace_squareRep, linkTrace_of_isotopyStep _ h, linkTrace_squareRep])
  | refl L => exact ⟨rfl, rfl⟩
  | symm L L' _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans L L' L'' _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] in

theorem modTwoDegree_of_isDisjointUnion {L P U : FramedLink I M}
    (h : FramedLink.IsDisjointUnion L P U) :
    modTwoDegree x₀ U = modTwoDegree x₀ L * modTwoDegree x₀ P ∧ componentWeight U = componentWeight
        L * componentWeight P :=
  single_componentWeight_inj (by
    rw [← linkTrace_squareRep, linkTrace_of_isDisjointUnion _ h, linkTrace_squareRep,
      linkTrace_squareRep, MonoidAlgebra.single_mul_single])

theorem modTwoDegree_of_isKauffmanTriple {L LA LB : FramedLink I M} (h : IsKauffmanTriple o L LA LB)
    :
    modTwoDegree x₀ LA = modTwoDegree x₀ L ∧ modTwoDegree x₀ LB = modTwoDegree x₀ L ∧
      componentWeight L + componentWeight LA + componentWeight LB = 0 := by
  classical
  have key := congrArg MonoidAlgebra.coeff (linkTrace_kauffmanTriple (squareRep x₀) h)
  simp only [linkTrace_squareRep, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero,
    MonoidAlgebra.coeff_single] at key
  have h₀ := DFunLike.congr_fun key (modTwoDegree x₀ L)
  have hA := DFunLike.congr_fun key (modTwoDegree x₀ LA)
  have hB := DFunLike.congr_fun key (modTwoDegree x₀ LB)
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.zero_apply] at h₀ hA hB
  by_cases h₁ : modTwoDegree x₀ LA = modTwoDegree x₀ L
  · by_cases h₂ : modTwoDegree x₀ LB = modTwoDegree x₀ L
    · exact ⟨h₁, h₂, by simpa [h₁, h₂] using h₀⟩
    · exact absurd (by simpa [h₁, Ne.symm h₂] using hB) (componentWeight_ne_zero LB)
  · by_cases h₂ : modTwoDegree x₀ LB = modTwoDegree x₀ L
    · exact absurd (by simpa [h₂, Ne.symm h₁] using hA) (componentWeight_ne_zero LA)
    · exact absurd (by simpa [h₁, h₂] using h₀) (componentWeight_ne_zero L)

theorem modTwoDegree_of_isTrivialCircleExtension {L L' : FramedLink I M}
    (h : IsTrivialCircleExtension o L L') :
    modTwoDegree x₀ L' = modTwoDegree x₀ L ∧ componentWeight L' = -2 * componentWeight L :=
  single_componentWeight_inj (by
    rw [← linkTrace_squareRep, linkTrace_trivialCircle _ h, linkTrace_squareRep,
      ← map_ofNat (algebraMap ℂ (MonoidAlgebra ℂ (SquareQuotient (FundamentalGroup M x₀)))) 2,
      ← map_neg, ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul])

variable (o) in
/-- **The degree is universal.** A function of links that is kept by isotopies, takes one value on
the three links of each Kauffman triple and is kept by trivial circles depends only on the degree
of the link. -/
theorem eq_of_modTwoDegree_eq (hE : finrank ℝ E = 3) {X : Type*} (c : FramedLink I M → X)
    (hiso : ∀ L L', L.IsIsotopic L' → c L = c L')
    (htriple : ∀ L LA LB, IsKauffmanTriple o L LA LB → c LA = c L ∧ c LB = c L)
    (hcircle : ∀ L L', IsTrivialCircleExtension o L L' → c L' = c L)
    {L L' : FramedLink I M} (h : modTwoDegree x₀ L = modTwoDegree x₀ L') : c L = c L' := by
  classical
  let Φ : SkeinModule o ℂ (-1) →ₗ[ℂ] X →₀ ℂ :=
    SkeinModule.lift (fun L => Finsupp.single (c L) (componentWeight L))
      (fun L L' hs => by
        rw [hiso L L' (.rel _ _ hs), (modTwoDegree_of_isIsotopic (x₀ := x₀) (.rel _ _ hs)).2])
      (fun L LA LB hT => by
        obtain ⟨-, -, hsum⟩ := modTwoDegree_of_isKauffmanTriple (x₀ := x₀) hT
        obtain ⟨hA, hB⟩ := htriple L LA LB hT
        simp only [hA, hB, Finsupp.smul_single, ← Finsupp.single_add, Units.val_neg, Units.val_one,
          inv_neg, inv_one, smul_eq_mul]
        exact congrArg _ (by linear_combination hsum))
      fun L L' hC => by
        rw [hcircle L L' hC, (modTwoDegree_of_isTrivialCircleExtension (x₀ := x₀) hC).2,
          Finsupp.smul_single]
        norm_num
  obtain ⟨μ, hμ, -, -, -, ψ, hψmul, hψone, hψ⟩ := exists_characterRingEquiv hE o x₀
    (mk_eq_of_loopRepresents_of_free (mk_eq_of_curve_eq o ℂ hE) (by simp) hE)
    (exists_crossing_relation hE o ℂ)
  have hTT : ∀ g h : FundamentalGroup M x₀, traceElement _ g * traceElement _ h =
      traceElement _ (g * h) + traceElement _ (g * h⁻¹) := fun g h => by
    simp only [← GroupSkein.equivCharacterRing_gen, ← map_mul, GroupSkein.gen_mul_gen, map_add]
  have hT1 : traceElement (FundamentalGroup M x₀) 1 = 2 := by
    rw [← GroupSkein.equivCharacterRing_gen, GroupSkein.gen_one, map_ofNat]
  -- the images of the products of traces are points with weights
  let P : List (FundamentalGroup M x₀) → characterRing (FundamentalGroup M x₀) := fun l =>
    (l.map fun g => -traceElement _ g).prod
  let Ψ : characterRing (FundamentalGroup M x₀) →ₗ[ℂ] X →₀ ℂ := Φ ∘ₗ ψ.symm.toLinearMap
  have hex : ∀ l, ∃ U : FramedLink I M, U.numComponents = l.length ∧
      ψ (SkeinModule.mk o ℂ (-1) U) = P l := by
    intro l
    induction l with
    | nil => exact ⟨FramedLink.emptyLink I M, rfl, hψone⟩
    | cons g l ih =>
      obtain ⟨U, hn, hU⟩ := ih
      obtain ⟨K, hK, hd, hKg⟩ := exists_knot_disjoint hE U g
      refine ⟨U.union K hd, by simp [FramedLink.union, hn, hK], ?_⟩
      rw [← hμ U K _ (FramedLink.isDisjointUnion_union U K hd), hψmul, hU,
        hψ K (fun _ => g) hKg, hK, mul_comm (P l)]
      simp [P]
  choose U hUn hUψ using hex
  let C : List (FundamentalGroup M x₀) → X := fun l => c (U l)
  have hP : ∀ l, Ψ (P l) = Finsupp.single (C l) ((-2 : ℂ) ^ l.length) := fun l => by
    rw [← hUψ l]
    show Φ (ψ.symm (ψ _)) = _
    rw [ψ.symm_apply_apply, SkeinModule.lift_mk, componentWeight, hUn]
  have hcons : ∀ g h l, C (g :: h :: l) = C (g * h :: l) ∧ C (g :: h :: l) = C (g * h⁻¹ :: l) := by
    intro g h l
    have hrel : P (g :: h :: l) = -P (g * h :: l) - P (g * h⁻¹ :: l) := by
      simp only [P, List.map_cons, List.prod_cons]
      linear_combination
        ((l.map fun g => -traceElement (FundamentalGroup M x₀) g).prod) *
          hTT g h
    have := congrArg Ψ hrel
    rw [map_sub, map_neg, hP, hP, hP] at this
    have := DFunLike.congr_fun this (C (g :: h :: l))
    simp only [List.length_cons, Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_apply,
      pow_succ] at this
    have hne : ((-2 : ℂ) ^ l.length) ≠ 0 := pow_ne_zero _ (by norm_num)
    constructor <;> by_contra hne' <;>
      simp only [eq_comm (a := C (g * h :: l)), eq_comm (a := C (g * h⁻¹ :: l)), if_true,
        hne', if_false] at this <;>
      split_ifs at this <;> apply hne <;>
      first | linear_combination this / 4 | linear_combination this / 2
  have hone : C [1] = C [] := by
    have hrel : P [1] = (-2 : ℂ) • P [] := by
      simp only [P, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hT1]
      rw [Algebra.smul_def, map_neg, map_ofNat, mul_one]
    have := congrArg Ψ hrel
    rw [map_smul, hP, hP, Finsupp.smul_single] at this
    simpa [Finsupp.single_eq_single_iff] using this
  have hlist : ∀ l, C l = C [l.prod] := by
    suffices key : ∀ l g, C (g :: l) = C [g * l.prod] by
      intro l
      cases l with
      | nil => exact hone.symm
      | cons g l => rw [key, List.prod_cons]
    intro l
    induction l with
    | nil => intro g; rw [List.prod_nil, mul_one]
    | cons h l ih => intro g; rw [(hcons g h l).1, ih, List.prod_cons, mul_assoc]
  let N : Subgroup (FundamentalGroup M x₀) :=
    { carrier := {n | ∀ a, C [a * n] = C [a]}
      one_mem' := fun a => by rw [mul_one]
      mul_mem' := fun {m n} hm hn a => by rw [← mul_assoc, hn, hm]
      inv_mem' := fun {n} hn a => by rw [← hn (a * n⁻¹), inv_mul_cancel_right] }
  have hN : ∀ h, h * h ∈ N := fun h a => by
    rw [← mul_assoc, ← (hcons (a * h) h []).1, (hcons (a * h) h []).2, mul_inv_cancel_right]
  have hclass : ∀ L : FramedLink I M, ∃ g : FundamentalGroup M x₀,
      c L = C [g] ∧ modTwoDegree x₀ L = squareClass g := by
    intro L
    obtain ⟨g, hg⟩ := exists_loopRepresents_curve L x₀
    refine ⟨(List.ofFn g).prod, ?_, ?_⟩
    · rw [← hlist]
      have hL : ψ (SkeinModule.mk o ℂ (-1) L) = P (List.ofFn g) := by
        simp [hψ L g hg, P, List.map_ofFn, List.prod_ofFn, Finset.prod_neg]
      have := congrArg Ψ hL
      rw [hP] at this
      change Φ (ψ.symm (ψ _)) = _ at this
      rw [ψ.symm_apply_apply, SkeinModule.lift_mk, Finsupp.single_eq_single_iff] at this
      exact (this.resolve_right fun hw => componentWeight_ne_zero L hw.1).1
    · rw [modTwoDegree_eq_prod L g hg, map_list_prod, List.map_ofFn, List.prod_ofFn]
      rfl
  obtain ⟨g, hcg, hdg⟩ := hclass L
  obtain ⟨g', hcg', hdg'⟩ := hclass L'
  have hmem : g⁻¹ * g' ∈ N := squareClass_ker_le hN (by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← hdg, ← hdg', h, inv_mul_cancel])
  rw [hcg, hcg', ← hmem g, mul_inv_cancel_left]

end Canon.Skein
