import Canon.Topology.Knot.FiniteType.LieWeightSystem.Span
import Canon.Topology.Knot.FiniteType.Vassiliev.Sanity
import Canon.Topology.Knot.FiniteType.ChordDiagram.Primitive.Sanity
import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra.Sanity

/-!
# Tests for metrized representations and the weight systems coming from Lie algebras

`MetrizedRep`: an abelian Lie algebra with a diagonal form acting through a character, and
`sl₂` with its trace form in the defining representation; the metric satisfies
`⟨[x, y], z⟩ = ⟨x, [y, z]⟩`, the zero form occurs for the zero Lie algebra only, and metrized Lie
algebras need not be semisimple.

The weight `MetrizedRep.repWeight` of a chord diagram: it is the trace of Kontsevich's element
of the enveloping algebra for any cut of the diagram and any basis of the Lie algebra (the two
choices of the definition do not matter), the dimension of the representation on the diagram
without chords, and in the two examples it takes the values `∑ aᵢ² / wᵢ` and its square, and
`3`, `-3/2`, `9/2` on one chord, two crossed chords and two nested chords.

`lieWeightSpan`: its elements vanish off degree `m`; in degree `0` it is the line of the
indicator of the empty diagram, in degree `1` it is zero, and in degree `2` it is not zero: the
renormalised weight system of the defining representation of `sl₂` is `-6` on the crossed
diagram, while abelian Lie algebras give `0` there. The unrenormalised weight system of degree
`1` is not in the span. In the degrees `0`, `1` and, over `ℚ`, `2` the span is the space
`weightSystem` of all weight systems of that degree (one-term and four-term relations): the
renormalisation kills the diagram with two chords that do not cross.
-/

namespace LieWeightSpanSanity

open LinearChordDiagram VassilievSanity

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {F : Type} [Field F]

/-- Property (the two choices in `MetrizedRep.repWeight` do not matter): on the closure of a
linear chord diagram `D` the weight of a metrized representation is the trace, in the
representation, of Kontsevich's element `φ_𝔤(D)` of the enveloping algebra, computed for `D`
itself and in any finite basis of the Lie algebra. -/
theorem repWeight_mk (R : MetrizedRep F) {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I F R.L) (D : LinearChordDiagram) :
    R.repWeight (.mk D) = LinearMap.trace F R.V (UniversalEnvelopingAlgebra.lift F
      (LieModule.toEnd F R.L R.V) (D.lieWeight R.B R.hB R.hBs R.hBi b)) := by
  have key : ∀ (n : ℕ) (c : Module.Basis (Fin n) F R.L) (E : LinearChordDiagram),
      ChordDiagram.mk E = ChordDiagram.mk D →
        E.lieWeight R.B R.hB R.hBs R.hBi c = D.lieWeight R.B R.hB R.hBs R.hBi b := fun n c E h => by
    rw [lieWeight_eq_of_mk_eq R.B R.hB R.hBs R.hBi c h,
      lieWeight_eq_of_basis R.B R.hB R.hBs R.hBi c b D]
  exact congrArg (fun u => LinearMap.trace F R.V
    (UniversalEnvelopingAlgebra.lift F (LieModule.toEnd F R.L R.V) u))
    (key _ _ _ (Quot.out_eq (ChordDiagram.mk D)))

/-- Value: on the diagram without chords the weight is the dimension of the representation. -/
theorem repWeight_empty (R : MetrizedRep F) :
    R.repWeight (.mk empty) = (Module.finrank F R.V : F) := by
  have := R.finiteDimensionalL
  rw [repWeight_mk R (Module.finBasis F R.L), lieWeight_empty, map_one, LinearMap.trace_one]

/-- Property: if the Lie algebra acts on the representation through a character `χ` of its
enveloping algebra, every element acting as a scalar, then the weight of a diagram is the value
of `χ` on Kontsevich's element times the dimension of the representation. -/
theorem repWeight_of_character (R : MetrizedRep F) {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I F R.L) (χ : UniversalEnvelopingAlgebra F R.L →ₐ[F] F)
    (hχ : ∀ (x : R.L) (v : R.V), ⁅x, v⁆ = χ (UniversalEnvelopingAlgebra.ι F x) • v)
    (D : LinearChordDiagram) :
    R.repWeight (.mk D) =
      χ (D.lieWeight R.B R.hB R.hBs R.hBi b) * (Module.finrank F R.V : F) := by
  rw [repWeight_mk R b]
  have h : UniversalEnvelopingAlgebra.lift F (LieModule.toEnd F R.L R.V) =
      (Algebra.ofId F (Module.End F R.V)).comp χ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x => LinearMap.ext fun v => ?_
    show UniversalEnvelopingAlgebra.lift F (LieModule.toEnd F R.L R.V)
      (UniversalEnvelopingAlgebra.ι F x) v =
        algebraMap F (Module.End F R.V) (χ (UniversalEnvelopingAlgebra.ι F x)) v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, Module.algebraMap_end_apply]
    exact hχ x v
  rw [h]
  show LinearMap.trace F R.V (algebraMap F (Module.End F R.V) _) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, smul_eq_mul]
  rfl

/-- Property: a matrix form of the representation computes the weight. If in coordinates `e`
of the representation the Lie algebra acts by the matrices `ρ (ι x)`, for an algebra morphism
`ρ` from the enveloping algebra to the matrices, the weight of a diagram is the trace of the
matrix of Kontsevich's element. -/
theorem repWeight_of_matrix (R : MetrizedRep F) {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I F R.L) {m : Type*} [Fintype m] [DecidableEq m] (e : R.V ≃ₗ[F] (m → F))
    (ρ : UniversalEnvelopingAlgebra F R.L →ₐ[F] Matrix m m F)
    (hρ : ∀ (x : R.L) (v : R.V), e ⁅x, v⁆ = (ρ (UniversalEnvelopingAlgebra.ι F x)).mulVec (e v))
    (D : LinearChordDiagram) :
    R.repWeight (.mk D) = Matrix.trace (ρ (D.lieWeight R.B R.hB R.hBs R.hBi b)) := by
  rw [repWeight_mk R b]
  have h : ((e.conjAlgEquiv F : Module.End F R.V ≃ₐ[F] Module.End F (m → F)) :
      Module.End F R.V →ₐ[F] Module.End F (m → F)).comp
        (UniversalEnvelopingAlgebra.lift F (LieModule.toEnd F R.L R.V)) =
      ((Matrix.toLinAlgEquiv' : Matrix m m F ≃ₐ[F] Module.End F (m → F)) :
        Matrix m m F →ₐ[F] Module.End F (m → F)).comp ρ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun x => LinearMap.ext fun v => ?_
    show e (UniversalEnvelopingAlgebra.lift F (LieModule.toEnd F R.L R.V)
      (UniversalEnvelopingAlgebra.ι F x) (e.symm v)) =
        Matrix.toLin' (ρ (UniversalEnvelopingAlgebra.ι F x)) v
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply, hρ,
      LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]
  have h' := AlgHom.congr_fun h (D.lieWeight R.B R.hB R.hBs R.hBi b)
  rw [← LinearMap.trace_conj' _ e]
  exact (congrArg (LinearMap.trace F (m → F)) h').trans (Matrix.trace_toLin'_eq _)

/-- Property (the source's form of invariance): the metric of a metrized representation
satisfies `⟨[x, y], z⟩ = ⟨x, [y, z]⟩`. -/
theorem form_lie_assoc (R : MetrizedRep F) (x y z : R.L) : R.B ⁅x, y⁆ z = R.B x ⁅y, z⁆ := by
  have h := R.hBi y x z
  rw [← lie_skew, map_neg, LinearMap.neg_apply, h, neg_neg]

end General

section Abelian

open LieAlgebra.DiagonalForm

variable {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n]

/-- The action of the abelian Lie algebra `n → F` on `F` through the character
`x ↦ ∑ aᵢ xᵢ`. -/
@[reducible] def characterAction (a : n → F) : LieRingModule (n → F) F where
  bracket x v := (∑ i, a i * x i) * v
  add_lie x y v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
  lie_add x v v' := mul_add _ _ _
  leibniz_lie x y v := by
    simp only [Ring.lie_def, mul_comm x y, sub_self, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_mul, zero_add]
    ring

omit [DecidableEq n] in
/-- The action through a character is linear. -/
theorem lieModule_characterAction (a : n → F) :
    @LieModule F (n → F) F _ _ _ _ _ (characterAction a) :=
  letI := characterAction a
  { smul_lie := fun c x v => by
      show (∑ i, a i * (c • x) i) * v = c • ((∑ i, a i * x i) * v)
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    lie_smul := fun c x v => by
      show (∑ i, a i * x i) * (c • v) = c • ((∑ i, a i * x i) * v)
      simp only [smul_eq_mul]
      ring }

/-- Example (an abelian metrized Lie algebra with a one-dimensional representation): the abelian
Lie algebra `n → F` with the diagonal form `∑ wᵢ xᵢ yᵢ`, all `wᵢ ≠ 0`, acting on `F` through the
character `x ↦ ∑ aᵢ xᵢ`. -/
def characterRep (w a : n → F) (hw : ∀ i, w i ≠ 0) : MetrizedRep F where
  L := n → F
  lieRing := LieRing.ofAssociativeRing
  lieAlgebra := LieAlgebra.ofAssociativeAlgebra
  B := form w
  hB := nondegenerate_form hw
  hBs := isSymm_form w
  hBi := lieInvariant_form w
  V := F
  lieRingModule := characterAction a
  lieModule := lieModule_characterAction a

/-- Value: the weight of the abelian example is the evaluation of Kontsevich's element at the
character. -/
theorem repWeight_characterRep (w a : n → F) (hw : ∀ i, w i ≠ 0) (D : LinearChordDiagram) :
    (characterRep w a hw).repWeight (.mk D) = evalAt a (D.lieWeight (form w)
      (nondegenerate_form hw) (isSymm_form w) (lieInvariant_form w) (Pi.basisFun F n)) := by
  refine (repWeight_of_character (characterRep w a hw) (Pi.basisFun F n) (evalAt a)
    (fun (x : n → F) (v : F) => ?_) D).trans ?_
  · show (∑ i, a i * x i) * v = evalAt a (UniversalEnvelopingAlgebra.ι F x) • v
    rw [evalAt_ι, smul_eq_mul]
  · show _ * ((Module.finrank F F : ℕ) : F) = _
    rw [Module.finrank_self, Nat.cast_one, mul_one]
    rfl

/-- Value: in the abelian example one chord has the weight `∑ aᵢ² / wᵢ`, the value of the
Casimir element at the character. -/
theorem repWeight_characterRep_theta (w a : n → F) (hw : ∀ i, w i ≠ 0) :
    (characterRep w a hw).repWeight (.mk VassilievSanity.theta) = ∑ i, a i ^ 2 / w i := by
  rw [repWeight_characterRep, evalAt_lieWeight_theta hw a]

/-- Value: in the abelian example two crossed chords have the square of the weight of one
chord. -/
theorem repWeight_characterRep_crossed (w a : n → F) (hw : ∀ i, w i ≠ 0) :
    (characterRep w a hw).repWeight (.mk crossed) = (∑ i, a i ^ 2 / w i) ^ 2 := by
  rw [repWeight_characterRep, evalAt_lieWeight_crossed hw a]

end Abelian

section Sl2

open LieAlgebra.Sl2Chevalley LieAlgebra.SpecialLinear

variable (K : Type) [Field K] [CharZero K]

/-- Example (a metrized Lie algebra of the source's kind with a representation): `sl₂` with the
trace form `(x, y) ↦ tr (x y)`, acting on `K²` by matrix multiplication, over a field of
characteristic zero. -/
def sl2Rep : MetrizedRep K where
  L := sl (Fin 2) K
  B := traceForm K
  hB := nondegenerate_traceForm K
  hBs := isSymm_traceForm K
  hBi := lieInvariant_traceForm K
  V := Fin 2 → K

/-- Value: the weight of the defining representation of `sl₂` is the trace of the matrix of
Kontsevich's element. -/
theorem repWeight_sl2Rep (D : LinearChordDiagram) :
    (sl2Rep K).repWeight (.mk D) = Matrix.trace (evalDefining (D.lieWeight (traceForm K)
      (nondegenerate_traceForm K) (isSymm_traceForm K) (lieInvariant_traceForm K) hefBasis)) :=
  repWeight_of_matrix (sl2Rep K) hefBasis (LinearEquiv.refl K (Fin 2 → K)) evalDefining
    (fun (x : sl (Fin 2) K) (v : Fin 2 → K) => by
      show x.val.mulVec v = (evalDefining (UniversalEnvelopingAlgebra.ι K x)).mulVec v
      rw [evalDefining_ι]) D

/-- Value: in the defining representation of `sl₂` one chord has weight `3`: the Casimir element
acts by `3/2` on a space of dimension `2`. -/
theorem repWeight_sl2Rep_theta : (sl2Rep K).repWeight (.mk VassilievSanity.theta) = 3 := by
  rw [repWeight_sl2Rep, evalDefining_lieWeight_theta, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  norm_num

/-- Value: in the defining representation of `sl₂` two crossed chords have weight `-3/2`. -/
theorem repWeight_sl2Rep_crossed : (sl2Rep K).repWeight (.mk crossed) = -3 / 2 := by
  rw [repWeight_sl2Rep, evalDefining_lieWeight_crossed, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  norm_num

/-- Value: in the defining representation of `sl₂` two nested chords have weight `9/2`; so the
weight is not a function of the number of chords. -/
theorem repWeight_sl2Rep_nested : (sl2Rep K).repWeight (.mk nested) = 9 / 2 := by
  rw [repWeight_sl2Rep, evalDefining_lieWeight_nested, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  norm_num

end Sl2

section Span

open ChordDiagram ChordDiagramPrimitiveSanity

variable {F : Type} [Field F]

/-- Instance: the degree-`m` part of the renormalised weight system of a metrized
representation comes from Lie algebras. -/
theorem renormalized_mem_lieWeightSpan (R : MetrizedRep F) (m : ℕ) :
    degreeIndicator F m * deframeWeight R.repWeight ∈ lieWeightSpan F m :=
  Submodule.subset_span ⟨R, rfl⟩

/-- Property: a weight system of degree `m` coming from Lie algebras vanishes on the chord
diagrams with a number of chords other than `m`. -/
theorem apply_eq_zero_of_mem_lieWeightSpan {m : ℕ} {w : ChordDiagram → F}
    (hw : w ∈ lieWeightSpan F m) {C : ChordDiagram} (hC : C.degree ≠ m) : w C = 0 := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨R, rfl⟩ := h
    simp only [Pi.mul_apply, degreeIndicator, if_neg hC, zero_mul]
  | zero => rfl
  | add w₁ w₂ _ _ h₁ h₂ => simp only [Pi.add_apply, h₁, h₂, add_zero]
  | smul c w _ h => simp only [Pi.smul_apply, h, smul_zero]

/-- Value: in degree `0` the renormalised weight system of a metrized representation is the
dimension of the representation times the indicator of the diagram without chords. -/
theorem degreeIndicator_zero_mul_deframeWeight (R : MetrizedRep F) :
    degreeIndicator F 0 * deframeWeight R.repWeight =
      (Module.finrank F R.V : F) • degreeIndicator F 0 := by
  funext C
  by_cases hC : C.degree = 0
  · rw [eq_mk_empty C hC]
    have h : deframeWeight R.repWeight (ChordDiagram.mk empty) =
        (Module.finrank F R.V : F) := (deframeWeight_empty R.repWeight).trans (repWeight_empty R)
    have h0 : degreeIndicator F 0 (ChordDiagram.mk empty) = 1 := if_pos rfl
    simp only [Pi.mul_apply, Pi.smul_apply, h, h0, one_mul, smul_eq_mul, mul_one]
  · simp only [Pi.mul_apply, Pi.smul_apply, degreeIndicator, if_neg hC, zero_mul, smul_zero]

/-- Value: the weight systems of degree `0` coming from Lie algebras are the multiples of the
indicator of the diagram without chords. -/
theorem lieWeightSpan_zero : lieWeightSpan F 0 = Submodule.span F {degreeIndicator F 0} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨R, rfl⟩
    show degreeIndicator F 0 * deframeWeight R.repWeight ∈ _
    rw [degreeIndicator_zero_mul_deframeWeight]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · refine Submodule.span_le.2 ?_
    rintro _ rfl
    have h := renormalized_mem_lieWeightSpan
      (characterRep (fun _ : Unit => (1 : F)) (fun _ => 0) (fun _ => one_ne_zero)) 0
    rw [degreeIndicator_zero_mul_deframeWeight] at h
    have h1 : (Module.finrank F (characterRep (fun _ : Unit => (1 : F)) (fun _ => 0)
        (fun _ => one_ne_zero)).V : F) = 1 := by
      show ((Module.finrank F F : ℕ) : F) = 1
      rw [Module.finrank_self, Nat.cast_one]
    rwa [h1, one_smul] at h

/-- Value: there is no nonzero weight system of degree `1` coming from Lie algebras: the
renormalisation kills the diagram with one chord. -/
theorem lieWeightSpan_one : lieWeightSpan F 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨R, rfl⟩
  show degreeIndicator F 1 * deframeWeight R.repWeight = 0
  funext C
  by_cases hC : C.degree = 1
  · rw [eq_mk_theta C hC]
    have h : deframeWeight R.repWeight (ChordDiagram.mk (isolatedChords 1)) = 0 :=
      deframeWeight_theta R.repWeight
    simp only [Pi.mul_apply, Pi.zero_apply, h, mul_zero]
  · simp only [Pi.mul_apply, Pi.zero_apply, degreeIndicator, if_neg hC, zero_mul]

/-- The crossed diagram on the circle has one cut only, the crossed linear diagram. -/
theorem out_mk_crossed : (Quot.out (ChordDiagram.mk crossed) : LinearChordDiagram) = crossed := by
  obtain ⟨hdeg, k, hk⟩ := (mk_eq_mk_iff_exists_shift crossed _).1
    (Quot.out_eq (ChordDiagram.mk crossed)).symm
  refine eq_of_pair_eq hdeg fun i hi => ?_
  have hi4 : i < 4 := by rw [hdeg] at hi; exact hi
  have h1 : ((Quot.out (ChordDiagram.mk crossed) : LinearChordDiagram).pair i + k) % 4 =
      crossed.pair ((i + k) % 4) := hk i hi4
  have h2 : (Quot.out (ChordDiagram.mk crossed) : LinearChordDiagram).pair i < 4 := by
    have := VassilievSanity.pair_lt _ hi
    rw [hdeg] at this
    exact this
  have e3 : crossed.pair ((i + k) % 4) = ((i + k) % 4 + 2) % 4 := by
    show (if (i + k) % 4 < 4 then ((i + k) % 4 + 2) % 4 else (i + k) % 4) = _
    rw [if_pos (Nat.mod_lt _ (by norm_num))]
  have e4 : crossed.pair i = (i + 2) % 4 := by
    show (if i < 4 then (i + 2) % 4 else i) = _
    rw [if_pos hi4]
  rw [e3] at h1
  rw [e4]
  omega

/-- Value (the renormalisation in degree two): on the crossed diagram the projection killing the
degree-one primitive takes a function `w` to `w(X) - w(Θ·Θ)`: the four subsets of the two chords
contribute `w(Θ·Θ) - 2 w(Θ·Θ) + w(X)`. -/
theorem deframeWeight_mk_crossed {S : Type*} [CommRing S] (w : ChordDiagram → S) :
    deframeWeight w (.mk crossed) =
      w (.mk crossed) - w (.mk (VassilievSanity.theta.concat VassilievSanity.theta)) := by
  show deframeWeight w (.mk crossed) = _
  unfold deframeWeight
  rw [out_mk_crossed]
  have hc : crossed.chords = {0, 1} := by decide
  have hθ : isolatedChords 1 = VassilievSanity.theta :=
    (ChordDiagramPrimitiveSanity.eq_theta_of_degree VassilievSanity.theta rfl).symm
  have h0 : crossed.restrict {0} = VassilievSanity.theta := by
    rw [← hθ]
    exact ChordDiagramPrimitiveSanity.eq_theta_of_degree _
      (by rw [degree_restrict _ (by rw [hc]; decide)]; rfl)
  have h1 : crossed.restrict {1} = VassilievSanity.theta := by
    rw [← hθ]
    exact ChordDiagramPrimitiveSanity.eq_theta_of_degree _
      (by rw [degree_restrict _ (by rw [hc]; decide)]; rfl)
  have h2 : isolatedChords 2 = VassilievSanity.theta.concat VassilievSanity.theta :=
    eq_of_pair_eq rfl fun i hi => by
      have hi4 : i < 4 := hi
      interval_cases i <;> rfl
  have h01 : crossed.restrict {0, 1} = crossed := by
    rw [← hc]
    exact ChordDiagramBialgebraSanity.restrict_chords crossed
  have he : isolatedChords 0 = empty := ChordDiagramPrimitiveSanity.eq_empty_of_degree _ rfl
  have hd : crossed.degree = 2 := rfl
  rw [hc, show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, restrict_empty, h0, h1, h01, hd]
  simp only [Finset.card_empty, Finset.card_singleton,
    Finset.card_pair (show (0 : ℕ) ≠ 1 by decide), Nat.sub_zero, Nat.sub_self,
    show 2 - 1 = 1 from rfl, he, h2, hθ, VassilievSanity.concat_empty,
    VassilievSanity.empty_concat]
  ring

/-- Value: the renormalised weight system of the defining representation of `sl₂` takes the value
`-6 = -3/2 - 9/2` on the crossed diagram with two chords. -/
theorem deframeWeight_sl2Rep_crossed (K : Type) [Field K] [CharZero K] :
    deframeWeight (sl2Rep K).repWeight (.mk crossed) = -6 := by
  rw [deframeWeight_mk_crossed, repWeight_sl2Rep_crossed, mk_concat_theta_theta,
    repWeight_sl2Rep_nested]
  norm_num

/-- Example: in degree `2` there is a nonzero weight system coming from Lie algebras, the one of
the defining representation of `sl₂`. -/
theorem lieWeightSpan_two_ne_bot (K : Type) [Field K] [CharZero K] : lieWeightSpan K 2 ≠ ⊥ := by
  intro h
  have hm := renormalized_mem_lieWeightSpan (sl2Rep K) 2
  rw [h, Submodule.mem_bot] at hm
  have h2 := congrFun hm (.mk crossed)
  have hi : degreeIndicator K 2 (ChordDiagram.mk crossed) = 1 := if_pos rfl
  simp only [Pi.mul_apply, Pi.zero_apply, hi, one_mul, deframeWeight_sl2Rep_crossed] at h2
  norm_num at h2

/-- Value: an abelian Lie algebra acting through a character gives nothing on the crossed
diagram: its weight there is the square of the weight of one chord, and so is the weight of two
chords side by side. -/
theorem deframeWeight_characterRep_crossed {n : Type} [Fintype n] [DecidableEq n]
    (w a : n → F) (hw : ∀ i, w i ≠ 0) :
    deframeWeight (characterRep w a hw).repWeight (.mk crossed) = 0 := by
  rw [deframeWeight_mk_crossed, repWeight_characterRep_crossed, repWeight_characterRep,
    lieWeight_concat, map_mul, evalAt_lieWeight_theta hw a, sq, sub_self]

/-- Non-example (the renormalisation matters): the degree-one part of the unrenormalised weight
system of the defining representation of `sl₂`, which is `3` on the diagram with one chord, does
not come from Lie algebras. -/
theorem degreeIndicator_one_mul_repWeight_sl2Rep_not_mem (K : Type) [Field K] [CharZero K] :
    degreeIndicator K 1 * (sl2Rep K).repWeight ∉ lieWeightSpan K 1 := by
  rw [lieWeightSpan_one, Submodule.mem_bot]
  intro h
  have h1 := congrFun h (.mk VassilievSanity.theta)
  have hi : degreeIndicator K 1 (ChordDiagram.mk VassilievSanity.theta) = 1 := if_pos rfl
  simp only [Pi.mul_apply, Pi.zero_apply, hi, one_mul, repWeight_sl2Rep_theta] at h1
  norm_num at h1

/-- A linear chord diagram with two chords is `Θ·Θ`, the crossed or the nested one. -/
theorem eq_of_degree_two (D : LinearChordDiagram) (h : D.degree = 2) :
    D = VassilievSanity.theta.concat VassilievSanity.theta ∨ D = crossed ∨ D = nested := by
  rcases degree_two_cases D h with ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p2, p3⟩
  · refine Or.inl (eq_of_pair_eq h fun i hi => ?_)
    have hi4 : i < 4 := by omega
    interval_cases i
    · rw [p0]; decide
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide
  · refine Or.inr (Or.inl (eq_of_pair_eq h fun i hi => ?_))
    have hi4 : i < 4 := by omega
    interval_cases i
    · rw [p0]; decide
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide
  · refine Or.inr (Or.inr (eq_of_pair_eq h fun i hi => ?_))
    have hi4 : i < 4 := by omega
    interval_cases i
    · rw [p0]; decide
    · rw [p1]; decide
    · rw [p2]; decide
    · rw [p3]; decide

/-- Value (the renormalisation in degree two, for any cut): on the closure of a linear diagram
`D` with two chords the sum defining the projection is `w(D) - w(Θ·Θ)`. -/
theorem deframe_sum_of_degree_two {S : Type*} [CommRing S] (w : ChordDiagram → S)
    (D : LinearChordDiagram) (h : D.degree = 2) :
    ∑ J ∈ D.chords.powerset, (-1) ^ (D.degree - J.card) *
        w (.mk ((isolatedChords (D.degree - J.card)).concat (D.restrict J))) =
      w (.mk D) - w (.mk (VassilievSanity.theta.concat VassilievSanity.theta)) := by
  have hθ : isolatedChords 1 = VassilievSanity.theta :=
    (ChordDiagramPrimitiveSanity.eq_theta_of_degree VassilievSanity.theta rfl).symm
  have h2 : isolatedChords 2 = VassilievSanity.theta.concat VassilievSanity.theta :=
    eq_of_pair_eq rfl fun i hi => by
      have hi4 : i < 4 := hi
      interval_cases i <;> rfl
  have he : isolatedChords 0 = empty := ChordDiagramPrimitiveSanity.eq_empty_of_degree _ rfl
  have key : ∀ p q : ℕ, p ≠ q → D.chords = {p, q} →
      ∑ J ∈ D.chords.powerset, (-1) ^ (D.degree - J.card) *
        w (.mk ((isolatedChords (D.degree - J.card)).concat (D.restrict J))) =
      w (.mk D) - w (.mk (VassilievSanity.theta.concat VassilievSanity.theta)) := by
    intro p q hpq hc
    have hp : D.restrict {p} = VassilievSanity.theta := by
      rw [← hθ]
      exact ChordDiagramPrimitiveSanity.eq_theta_of_degree _
        (by rw [degree_restrict _ (by rw [hc]; simp)]; rfl)
    have hq : D.restrict {q} = VassilievSanity.theta := by
      rw [← hθ]
      exact ChordDiagramPrimitiveSanity.eq_theta_of_degree _
        (by rw [degree_restrict _ (by rw [hc]; simp)]; rfl)
    have hpq' : D.restrict {p, q} = D := by
      rw [← hc]
      exact ChordDiagramBialgebraSanity.restrict_chords D
    have hs : ({q} : Finset ℕ).powerset = {∅, {q}} := by
      ext J
      simp [Finset.subset_singleton_iff]
    rw [hc, Finset.sum_powerset_insert (by simpa using hpq), hs,
      Finset.sum_pair (by simp), Finset.sum_pair (by simp), Finset.insert_empty, restrict_empty,
      hp, hq, hpq', h]
    simp only [Finset.card_empty, Finset.card_singleton, Finset.card_pair hpq, Nat.sub_zero,
      Nat.sub_self, show 2 - 1 = 1 from rfl, he, h2, hθ, VassilievSanity.concat_empty,
      VassilievSanity.empty_concat]
    ring
  rcases eq_of_degree_two D h with rfl | rfl | rfl
  · exact key 0 2 (by decide) (by decide)
  · exact key 0 1 (by decide) (by decide)
  · exact key 0 1 (by decide) (by decide)

/-- Value (the one-term relation in degree two): the projection killing the degree-one primitive
takes every function to one that vanishes on the diagram with two chords that do not cross,
whichever cut of it is used. -/
theorem deframeWeight_mk_nested {S : Type*} [CommRing S] (w : ChordDiagram → S) :
    deframeWeight w (.mk nested) = 0 := by
  show deframeWeight w (.mk nested) = 0
  unfold deframeWeight
  rw [deframe_sum_of_degree_two w _ (degree_out _),
    show ChordDiagram.mk (Quot.out (ChordDiagram.mk nested)) = ChordDiagram.mk nested from
      Quot.out_eq _, mk_concat_theta_theta, sub_self]

/-- Value: in degree `2` the renormalised weight system of a metrized representation over `ℚ`
is its value on the crossed diagram times the function that is `1` there and `0` elsewhere. -/
theorem degreeIndicator_two_mul_deframeWeight (R : MetrizedRep ℚ) :
    degreeIndicator ℚ 2 * deframeWeight R.repWeight =
      deframeWeight R.repWeight (.mk crossed) • crossFunctional := by
  funext C
  by_cases hC : C.degree = 2
  · have hi : degreeIndicator ℚ 2 C = 1 := if_pos hC
    rcases eq_mk_crossed_or_nested_of_degree_eq_two C hC with rfl | rfl
    · rw [Pi.mul_apply, hi, one_mul, Pi.smul_apply, crossFunctional_mk_crossed, smul_eq_mul,
        mul_one]
    · rw [Pi.mul_apply, hi, one_mul, Pi.smul_apply, crossFunctional_mk_nested, smul_eq_mul,
        mul_zero, deframeWeight_mk_nested]
  · rw [Pi.mul_apply, Pi.smul_apply, show degreeIndicator ℚ 2 C = 0 from if_neg hC, zero_mul,
      (VassilievAgreement.mem_weightSystem_iff.1 crossFunctional_mem).1 C hC, smul_zero]

/-- Value (the source's ambient space, degree `0`): the weight systems of degree `0` coming from
Lie algebras are all the weight systems of degree `0`. -/
theorem lieWeightSpan_zero_eq_weightSystem : lieWeightSpan F 0 = weightSystem F 0 := by
  rw [lieWeightSpan_zero]
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ rfl
    exact emptyFunctional_mem F
  · intro W hW
    rw [eq_smul_emptyFunctional F hW]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Value (the source's ambient space, degree `1`): in degree `1` there is no weight system but
zero, and none comes from Lie algebras. -/
theorem lieWeightSpan_one_eq_weightSystem : lieWeightSpan F 1 = weightSystem F 1 :=
  lieWeightSpan_one.trans (weightSystem_one F).symm

/-- Value (the source's ambient space, degree `2`): over `ℚ` the weight systems of degree `2`
coming from Lie algebras are all the weight systems of degree `2`, the multiples of the function
that is `1` on the crossed diagram; in particular they satisfy the one-term and the four-term
relations, and `sl₂` alone spans them. -/
theorem lieWeightSpan_two_eq_weightSystem : lieWeightSpan ℚ 2 = weightSystem ℚ 2 := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨R, rfl⟩
    show degreeIndicator ℚ 2 * deframeWeight R.repWeight ∈ _
    rw [degreeIndicator_two_mul_deframeWeight]
    exact Submodule.smul_mem _ _ crossFunctional_mem
  · intro W hW
    have h := renormalized_mem_lieWeightSpan (sl2Rep ℚ) 2
    rw [degreeIndicator_two_mul_deframeWeight, deframeWeight_sl2Rep_crossed] at h
    have h6 : crossFunctional ∈ lieWeightSpan ℚ 2 := by
      have := Submodule.smul_mem _ (-6 : ℚ)⁻¹ h
      rwa [smul_smul, show (-6 : ℚ)⁻¹ * -6 = 1 by norm_num, one_smul] at this
    rw [eq_smul_crossFunctional hW]
    exact Submodule.smul_mem _ _ h6

end Span

section Structure

variable {F : Type} [Field F]

/-- Non-example: the zero form is the metric of the zero Lie algebra only. -/
theorem subsingleton_of_form_eq_zero (R : MetrizedRep F) (h : R.B = 0) : Subsingleton R.L := by
  have hs := R.hBs.isRefl.nondegenerate_iff_separatingLeft.1 R.hB
  refine ⟨fun x y => ?_⟩
  rw [hs x fun z => by rw [h]; rfl, hs y fun z => by rw [h]; rfl]

/-- Example (metrized is wider than semisimple): there is a metrized representation whose Lie
algebra is abelian and not zero. -/
theorem exists_abelian_metrizedRep : ∃ R : MetrizedRep ℚ, IsLieAbelian R.L ∧ Nontrivial R.L :=
  ⟨characterRep (fun _ : Unit => (1 : ℚ)) (fun _ => 1) (fun _ => one_ne_zero),
    ⟨fun (x y : Unit → ℚ) => by
      show x * y - y * x = 0
      rw [mul_comm, sub_self]⟩,
    (inferInstance : Nontrivial (Unit → ℚ))⟩

/-- Example (a metric is not an inner product): the metric of a metrized Lie algebra may vanish
on a nonzero vector; for `sl₂` with its trace form, `tr (e e) = 0`. -/
theorem exists_isotropic_metrizedRep : ∃ (R : MetrizedRep ℚ) (x : R.L), x ≠ 0 ∧ R.B x x = 0 := by
  refine ⟨sl2Rep ℚ, LieAlgebra.Sl2Chevalley.e ℚ, fun h => ?_, ?_⟩
  · have h1 : (LieAlgebra.Sl2Chevalley.e ℚ).val 0 1 = (0 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 := by
      rw [h]
      rfl
    simp [LieAlgebra.Sl2Chevalley.val_e] at h1
  · show LieAlgebra.Sl2Chevalley.traceForm ℚ (LieAlgebra.Sl2Chevalley.e ℚ)
      (LieAlgebra.Sl2Chevalley.e ℚ) = 0
    rw [LieAlgebra.Sl2Chevalley.traceForm_apply]
    simp [LieAlgebra.Sl2Chevalley.val_e]

end Structure

end LieWeightSpanSanity
