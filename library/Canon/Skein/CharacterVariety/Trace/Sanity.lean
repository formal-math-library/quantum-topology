import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.CharacterVariety.Trace.Widening.CharacterVarietyOfPoint
import Canon.Skein.CharacterVariety.Trace.Widening.InvolutionCharTwo
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein

section General

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- The universal property, existence: `h_ρ` sends the entries of `j_{G,n}(g)` to those of
`ρ(g)`. -/
@[simp]
theorem SLRepRing.lift_universalRep {S : Type*} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S))
    (g : G) (i j : Fin n) :
    SLRepRing.lift ρ ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      (ρ g : Matrix (Fin n) (Fin n) S) i j :=
  aeval_X (R := R) (fun y : G × Fin n × Fin n => (ρ y.1 : Matrix (Fin n) (Fin n) S) y.2.1 y.2.2)
    (g, i, j)

/-- The universal property, uniqueness: an `R`-algebra map out of `Rep_n^R(G)` is determined by its
values on the entries of `j_{G,n}`. -/
theorem SLRepRing.algHom_ext {S : Type*} [CommRing S] [Algebra R S]
    {f f' : SLRepRing R n G →ₐ[R] S}
    (h : ∀ g i j, f ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j) =
      f' ((universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j)) : f = f' :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun x => h x.1 x.2.1 x.2.2)

universe u v in
/-- The pair `(Rep_n^R(G), j_{G,n})` is determined up to isomorphism: any pair `(B, j')` with the
universal property is isomorphic to it by an `R`-algebra isomorphism carrying `j_{G,n}` to `j'`. -/
theorem SLRepRing.exists_algEquiv_of_universal {R : Type u} [CommRing R] {n : ℕ} {G : Type v}
    [Group G] {B : Type (max u v)} [CommRing B] [Algebra R B] (j' : G →* SL(n, B))
    (huniv : ∀ (S : Type (max u v)) [CommRing S] [Algebra R S] (ρ : G →* SL(n, S)),
      ∃! h : B →ₐ[R] S, ∀ g,
        (j' g : Matrix (Fin n) (Fin n) B).map h = (ρ g : Matrix (Fin n) (Fin n) S)) :
    ∃ e : SLRepRing R n G ≃ₐ[R] B, ∀ g,
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).map e =
        (j' g : Matrix (Fin n) (Fin n) B) := by
  have hf : ∀ g, (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).map
      (SLRepRing.lift j') = (j' g : Matrix (Fin n) (Fin n) B) := fun g =>
    Matrix.ext fun i j => SLRepRing.lift_universalRep j' g i j
  obtain ⟨k, hk, -⟩ := huniv (SLRepRing R n G) (universalRep R n G)
  have hkf : k.comp (SLRepRing.lift j') = AlgHom.id R (SLRepRing R n G) :=
    SLRepRing.algHom_ext fun g i j => by
      rw [AlgHom.comp_apply, SLRepRing.lift_universalRep, AlgHom.id_apply]
      exact congrFun (congrFun (hk g) i) j
  have hfk : (SLRepRing.lift j').comp k = AlgHom.id R B :=
    (huniv B j').unique
      (fun g => Matrix.ext fun i j =>
        (congrArg (SLRepRing.lift j') (congrFun (congrFun (hk g) i) j)).trans
          (SLRepRing.lift_universalRep j' g i j))
      (fun g => Matrix.ext fun i j => rfl)
  exact ⟨AlgEquiv.ofAlgHom (SLRepRing.lift j') k hfk hkf, hf⟩

/-- For the trivial group, `Rep_n^R(1) ≅ R` (the structure map is bijective). -/
theorem SLRepRing.algebraMap_bijective_punit :
    Function.Bijective (algebraMap R (SLRepRing R n PUnit)) := by
  have hid : (Algebra.ofId R (SLRepRing R n PUnit)).comp (SLRepRing.lift 1) = AlgHom.id R _ :=
    SLRepRing.algHom_ext fun g i j => by
      obtain rfl : g = 1 := Subsingleton.elim _ _
      rw [AlgHom.comp_apply, SLRepRing.lift_universalRep, map_one, map_one, AlgHom.id_apply,
        Algebra.ofId_apply]
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
  refine ⟨fun a b hab => ?_, fun x => ⟨SLRepRing.lift 1 x, DFunLike.congr_fun hid x⟩⟩
  simpa using congrArg (SLRepRing.lift (R := R) (n := n) (1 : PUnit →* SL(n, R))) hab

/-- Naturality of the action: `h_ρ ∘ f_A = h_{A⁻¹ ρ A}`. -/
theorem SLRepRing.lift_conjAction {S : Type*} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S))
    (A : GL (Fin n) R) (x : SLRepRing R n G) :
    SLRepRing.lift ρ (conjAction R n G A x) = SLRepRing.lift (conjRep A ρ) x := by
  refine DFunLike.congr_fun (SLRepRing.algHom_ext (f := (SLRepRing.lift ρ).comp
    (conjAction R n G A)) fun g i j => ?_) x
  rw [AlgHom.comp_apply, conjAction, SLRepRing.lift_universalRep, SLRepRing.lift_universalRep]
  change SLRepRing.lift ρ (((((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
      GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A : GL (Fin n) (SLRepRing R n G)) :
        Matrix (Fin n) (Fin n) (SLRepRing R n G))) i j) =
    ((((GeneralLinearGroup.map (algebraMap R S) A)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
      (ρ g : Matrix (Fin n) (Fin n) S) *
      ((GeneralLinearGroup.map (algebraMap R S) A : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) i j
  simp only [← Matrix.GeneralLinearGroup.map_inv, Matrix.mul_apply, map_sum, map_mul,
    GeneralLinearGroup.map_apply, AlgHom.commutes, SLRepRing.lift_universalRep]

/-- Characterisation: `χ_g(ρ) = Tr ρ(g)`, i.e. `h_ρ(Tr j_{G,n}(g)) = Tr ρ(g)`. -/
theorem SLRepRing.lift_characterTrace {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) (g : G) :
    SLRepRing.lift ρ (characterTrace R n G g : SLRepRing R n G) =
      (ρ g : Matrix (Fin n) (Fin n) S).trace := by
  change SLRepRing.lift ρ
    (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).trace = _
  rw [AddMonoidHom.map_trace]
  congr 1
  ext i j
  exact SLRepRing.lift_universalRep ρ g i j

/-- Evaluation `K[X_n(G)] → S` at a representation `ρ` into a reduced ring `S`. -/
def evalRed {S : Type*} [CommRing S] [Algebra R S] [IsReduced S] (ρ : G →* SL(n, S)) :
    ReducedCharacterRing R n G →ₐ[R] S :=
  Ideal.Quotient.liftₐ _ ((SLRepRing.lift ρ).comp (characterRing R n G).val) fun _ ha =>
    ((mem_nilradical.1 ha).map _).eq_zero

/-- Characterisation in `K[X_n(G)]`: the function `χ_g` takes the value `Tr ρ(g)` at `ρ`. -/
theorem evalRed_traceFunction {S : Type*} [CommRing S] [Algebra R S] [IsReduced S]
    (ρ : G →* SL(n, S)) (g : G) :
    evalRed ρ (traceFunction R n G g) = (ρ g : Matrix (Fin n) (Fin n) S).trace :=
  SLRepRing.lift_characterTrace ρ g

/-- `χ_e = n`, the trace of the `n × n` identity matrix. -/
theorem traceFunction_one : traceFunction R n G 1 = n := by
  rw [traceFunction, ← map_natCast (Ideal.Quotient.mk (nilradical (characterRing R n G)))]
  congr 1
  apply Subtype.ext
  simp [characterTrace]

/-- The Fricke–Klein identity `χ_g χ_h = χ_{gh} + χ_{gh⁻¹}` is an SL₂-trace identity for
every group `G` and all `g, h ∈ G`. -/
theorem isSLTraceIdentity_fricke (g h : G) :
    IsSLTraceIdentity R 2 G (X g * X h - X (g * h) - X (g * h⁻¹)) := by
  have key : characterTrace R 2 G g * characterTrace R 2 G h - characterTrace R 2 G (g * h) -
      characterTrace R 2 G (g * h⁻¹) = 0 := by
    apply Subtype.ext
    simp only [characterTrace, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_zero,
      map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
      trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  rw [IsSLTraceIdentity, map_sub, map_sub, map_mul, aeval_X, aeval_X, aeval_X, aeval_X]
  simp only [traceFunction, ← map_mul, ← map_sub, key, map_zero]

end General

section Explicit

/-- The unipotent `[[1, 1], [0, 1]] ∈ SL₂(ℚ)`. -/
def unipotentSL : SL(2, ℚ) := ⟨!![1, 1; 0, 1], by norm_num [det_fin_two]⟩

/-- `diag(2, 1/2) ∈ SL₂(ℚ)`. -/
def diagSL : SL(2, ℚ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

/-- `diag(2, 1) ∈ GL₂(ℚ)`. -/
def diagGL : GL (Fin 2) ℚ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Non-instance: the entry `x^U_{12}` of the universal representation is not `GL₂(ℚ)`-invariant
(conjugating by `diag(2, 1)` halves it), so the action is not trivial and the character ring is
not the whole representation ring. -/
theorem universalRep_entry_not_mem_characterRing :
    (universalRep ℚ 2 SL(2, ℚ) unipotentSL : Matrix (Fin 2) (Fin 2) (SLRepRing ℚ 2 SL(2, ℚ))) 0 1 ∉
      characterRing ℚ 2 SL(2, ℚ) := by
  intro h
  have h1 := congrArg (SLRepRing.lift (MonoidHom.id SL(2, ℚ)))
    ((AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 h diagGL))
  rw [AlgHom.id_apply, SLRepRing.lift_conjAction, SLRepRing.lift_universalRep,
    SLRepRing.lift_universalRep] at h1
  change (!![1 / 2, 0; 0, 1] * !![1, 1; 0, 1] * !![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 =
    (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 at h1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h1

/-- Agreement: the global sections of `𝒳_n(G)` are the universal character ring. -/
theorem slnCharacterVariety_globalSections (R : Type*) [CommRing R] (n : ℕ) (G : Type*)
    [Group G] :
    Nonempty ((slnCharacterVariety R n G).presheaf.obj (Opposite.op ⊤) ≅
      CommRingCat.of (characterRing R n G)) :=
  ⟨AlgebraicGeometry.Scheme.ΓSpecIso _⟩

/-- Non-instance: `χ_D - 2`, `D = diag(2, 1/2)`, is not an SL₂-trace identity of `SL₂(ℚ)` (it does
not vanish at the tautological representation, although it vanishes at the trivial one). -/
theorem not_isSLTraceIdentity_trace_sub_two :
    ¬ IsSLTraceIdentity ℚ 2 SL(2, ℚ) (X diagSL - C 2) := by
  intro h
  rw [IsSLTraceIdentity, map_sub, aeval_X, aeval_C] at h
  have h1 := congrArg (evalRed (MonoidHom.id SL(2, ℚ))) h
  rw [map_sub, map_zero, AlgHom.commutes, evalRed_traceFunction] at h1
  change (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ).trace - algebraMap ℚ ℚ 2 = 0 at h1
  norm_num [trace_fin_two] at h1

/-- Conjugate representations define the same point of the character variety. -/
theorem pointOf_conjRep {π : Type*} [Group π] (ρ : π →* SL(2, ℂ)) (A : GL (Fin 2) ℂ) :
    sl2CharacterVariety.mk (conjRep A ρ) = sl2CharacterVariety.mk ρ := by
  have key : ∀ x ∈ characterRing ℂ 2 π, SLRepRing.lift (conjRep A ρ) x = SLRepRing.lift ρ x :=
    fun x hx => by
      rw [← SLRepRing.lift_conjAction, (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hx A),
        AlgHom.id_apply]
  refine MaximalSpectrum.ext (Ideal.ext fun x => ?_)
  simp only [sl2CharacterVariety.mk, RingHom.mem_ker, AlgHom.comp_apply, Subalgebra.coe_val,
    key x x.2]

/-- Degenerate case: `SL_1` is trivial, so `χ_g - 1` is an `SL_1`-trace identity. -/
theorem isSLTraceIdentity_one_sub (R : Type*) [CommRing R] (G : Type*) [Group G]
    (g : G) : IsSLTraceIdentity R 1 G (X g - 1) := by
  have key : characterTrace R 1 G g = 1 := by
    apply Subtype.ext
    have h := SpecialLinearGroup.det_coe (universalRep R 1 G g)
    rw [det_fin_one] at h
    change (universalRep R 1 G g : Matrix (Fin 1) (Fin 1) (SLRepRing R 1 G)).trace = 1
    rw [trace_fin_one, h]
  rw [IsSLTraceIdentity, map_sub, aeval_X, map_one, traceFunction, key, map_one,
    sub_self]

/-- `diag(2, 1/2) ∈ SL₂(ℂ)`. -/
def diagSLC : SL(2, ℂ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two]⟩

/-- Non-instance: representations with different traces (the trivial one and the tautological one
of `SL₂(ℂ)`, with traces `2 ≠ 5/2` at `diag(2, 1/2)`) define different points. -/
theorem pointOf_one_ne_pointOf_id :
    sl2CharacterVariety.mk (1 : SL(2, ℂ) →* SL(2, ℂ)) ≠
      sl2CharacterVariety.mk (MonoidHom.id SL(2, ℂ)) := by
  intro h
  have hmem : characterTrace ℂ 2 SL(2, ℂ) diagSLC - algebraMap ℂ _ 2 ∈
      (sl2CharacterVariety.mk (1 : SL(2, ℂ) →* SL(2, ℂ))).asIdeal := by
    simp only [sl2CharacterVariety.mk, RingHom.mem_ker, map_sub, AlgHom.comp_apply,
      Subalgebra.coe_val, SLRepRing.lift_characterTrace, AlgHom.commutes]
    norm_num
  rw [h] at hmem
  simp only [sl2CharacterVariety.mk, RingHom.mem_ker, map_sub, AlgHom.comp_apply,
    Subalgebra.coe_val, SLRepRing.lift_characterTrace, AlgHom.commutes] at hmem
  change (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ).trace - algebraMap ℂ ℂ 2 = 0 at hmem
  norm_num [trace_fin_two] at hmem

/-- Test (the checkable half, once-punctured torus): the Markov-type relation
`tr[a,b] = x² + y² + z² - xyz - 2`, `x = χ_a`, `y = χ_b`, `z = χ_{ab}`, in the universal
character ring. -/
theorem characterTrace_commutator {G : Type*} [Group G] (a b : G) :
    characterTrace ℂ 2 G (a * b * a⁻¹ * b⁻¹) = characterTrace ℂ 2 G a ^ 2 +
      characterTrace ℂ 2 G b ^ 2 + characterTrace ℂ 2 G (a * b) ^ 2 -
      characterTrace ℂ 2 G a * characterTrace ℂ 2 G b * characterTrace ℂ 2 G (a * b)
      - 2 := by
  have ha := SpecialLinearGroup.det_coe (universalRep ℂ 2 G a)
  have hb := SpecialLinearGroup.det_coe (universalRep ℂ 2 G b)
  rw [det_fin_two] at ha hb
  apply Subtype.ext
  simp only [characterTrace, Subalgebra.coe_sub, Subalgebra.coe_add,
    Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_inv,
    SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  rw [show ((2 : characterRing ℂ 2 G) : SLRepRing ℂ 2 G) = 2 from rfl]
  set A := (universalRep ℂ 2 G a : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G))
  set B := (universalRep ℂ 2 G b : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G))
  linear_combination ((A 0 0 + A 1 1) ^ 2 - 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * hb
    + ((B 0 0 + B 1 1) ^ 2 - 2) * ha

/-- Degenerate case: the character variety of the trivial group is a single point. -/
theorem sl2CharacterVariety_punit_subsingleton : Subsingleton (sl2CharacterVariety PUnit) := by
  have hsurj : ∀ x : characterRing ℂ 2 PUnit, ∃ c : ℂ, algebraMap ℂ _ c = x := fun x => by
    obtain ⟨c, hc⟩ := (SLRepRing.algebraMap_bijective_punit (R := ℂ) (n := 2)).2 x.1
    exact ⟨c, Subtype.ext hc⟩
  have hbot : ∀ M : sl2CharacterVariety PUnit, M.asIdeal = ⊥ := fun M => by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨c, rfl⟩ := hsurj x
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hx ((IsUnit.mk0 c hc).map _)) M.isMaximal.ne_top
  exact ⟨fun M M' => MaximalSpectrum.ext (by rw [hbot, hbot])⟩

end Explicit

section Circle

/-- `diag(eᵗ, e⁻ᵗ) ∈ SL₂(ℂ)`. -/
def expDiagSL (t : ℝ) : SL(2, ℂ) :=
  ⟨diagonal ![Complex.exp t, Complex.exp (-t)], by
    simp [det_diagonal, Fin.prod_univ_two, ← Complex.exp_add]⟩

/-- `t ↦ diag(eᵗ, e⁻ᵗ)` turns sums into products. -/
theorem expDiagSL_add (s t : ℝ) : expDiagSL (s + t) = expDiagSL s * expDiagSL t := by
  apply Subtype.ext
  change diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.exp_add, mul_comm]

/-- Representations that differ in trace at one element define different points: if
`Tr ψ(g) ≠ 2`, then `[ψ]` is not the point of the trivial representation. -/
theorem pointOf_one_ne_of_trace_ne {π : Type*} [Group π] (ψ : π →* SL(2, ℂ)) (g : π)
    (hg : (ψ g : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 2) :
    sl2CharacterVariety.mk (1 : π →* SL(2, ℂ)) ≠ sl2CharacterVariety.mk ψ := by
  intro h
  have hmem : characterTrace ℂ 2 π g - algebraMap ℂ _ 2 ∈
      (sl2CharacterVariety.mk (1 : π →* SL(2, ℂ))).asIdeal := by
    simp only [sl2CharacterVariety.mk, RingHom.mem_ker, map_sub, AlgHom.comp_apply,
      Subalgebra.coe_val, SLRepRing.lift_characterTrace, AlgHom.commutes]
    norm_num
  rw [h] at hmem
  simp only [sl2CharacterVariety.mk, RingHom.mem_ker, map_sub, AlgHom.comp_apply,
    Subalgebra.coe_val, SLRepRing.lift_characterTrace, AlgHom.commutes] at hmem
  exact hg (by simpa [sub_eq_zero] using hmem)

end Circle

/-- The SL₂(ℂ) character variety of the circle `ℝ/ℤ` has two distinct points, the trivial
character and the character of `γ ↦ diag(e^{w(γ)}, e^{-w(γ)})`, `w` the winding number through the
covering `ℝ → ℝ/ℤ` (trace `e + e⁻¹ ≠ 2` at a loop of winding number one). This rules out both
junk values of a type-valued definition, the empty type and the one-point type.
Catalogue: qt-def-sl2-c-character-variety. -/
theorem sl2CharacterVarietyOfSpace_addCircle_nontrivial :
    Nontrivial (sl2CharacterVarietyOfSpace (AddCircle (1 : ℝ))) := by
  have hp := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative
  obtain ⟨t, ht⟩ :=
    QuotientAddGroup.mk_surjective (PathConnectedSpace.nonempty (X := AddCircle (1 : ℝ))).some
  let e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹'
      {(PathConnectedSpace.nonempty (X := AddCircle (1 : ℝ))).some} := ⟨t, ht⟩
  let φ := hp.fundamentalGroupToMulOpposite e
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective e
    (MulOpposite.op (Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩))
  let ψ : PathConnectedSpace.FundamentalGroup (AddCircle (1 : ℝ)) →* SL(2, ℂ) :=
    MonoidHom.mk' (fun g => expDiagSL ((φ g.unop).unop.toAdd : ℝ)) fun g h => by
      simp only [MulOpposite.unop_mul, map_mul, toAdd_mul, AddSubgroup.coe_add, expDiagSL_add]
  refine ⟨sl2CharacterVariety.mk 1, sl2CharacterVariety.mk ψ,
    pointOf_one_ne_of_trace_ne ψ (MulOpposite.op γ) ?_⟩
  change (expDiagSL ((φ γ).unop.toAdd : ℝ) : Matrix (Fin 2) (Fin 2) ℂ).trace ≠ 2
  rw [show φ γ = _ from hγ]
  have h2 : (2 : ℝ) < Real.exp 1 + Real.exp (-1) := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero
    have := Real.exp_pos (-1)
    linarith
  have key : (expDiagSL 1 : Matrix (Fin 2) (Fin 2) ℂ).trace =
      ((Real.exp 1 + Real.exp (-1) : ℝ) : ℂ) := by
    simp [expDiagSL, trace_diagonal, Fin.sum_univ_two]
  simpa [key] using fun h => h2.ne' (Complex.ofReal_injective (by simpa using h))

section ConjAction

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- Conjugating a representation by `A` and then by `B` is conjugating it by `A B`:
`B⁻¹ (A⁻¹ ρ A) B = (A B)⁻¹ ρ (A B)`. -/
theorem conjRep_conjRep {S : Type*} [CommRing S] [Algebra R S] (A B : GL (Fin n) R)
    (ρ : G →* SL(n, S)) : conjRep B (conjRep A ρ) = conjRep (A * B) ρ := by
  refine MonoidHom.ext fun g => Subtype.ext ?_
  change (((GeneralLinearGroup.map (algebraMap R S) B)⁻¹ : GL (Fin n) S) :
      Matrix (Fin n) (Fin n) S) *
    ((((GeneralLinearGroup.map (algebraMap R S) A)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
      (ρ g : Matrix (Fin n) (Fin n) S) *
      ((GeneralLinearGroup.map (algebraMap R S) A : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) *
    ((GeneralLinearGroup.map (algebraMap R S) B : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
    (((GeneralLinearGroup.map (algebraMap R S) (A * B))⁻¹ : GL (Fin n) S) :
      Matrix (Fin n) (Fin n) S) * (ρ g : Matrix (Fin n) (Fin n) S) *
    ((GeneralLinearGroup.map (algebraMap R S) (A * B) : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

/-- Conjugating by the unit matrix does nothing. -/
theorem conjRep_one {S : Type*} [CommRing S] [Algebra R S] (ρ : G →* SL(n, S)) :
    conjRep (1 : GL (Fin n) R) ρ = ρ := by
  refine MonoidHom.ext fun g => Subtype.ext ?_
  change (((GeneralLinearGroup.map (algebraMap R S) 1)⁻¹ : GL (Fin n) S) :
      Matrix (Fin n) (Fin n) S) * (ρ g : Matrix (Fin n) (Fin n) S) *
      ((GeneralLinearGroup.map (algebraMap R S) 1 : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = _
  rw [map_one, inv_one, Units.val_one, one_mul, mul_one]

/-- The value of `f_A` on the universal representation: `f_A (j(g)) = A⁻¹ j(g) A`, entry by
entry. -/
theorem conjAction_universalRep (A : GL (Fin n) R) (g : G) :
    (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)).map (conjAction R n G A) =
      (((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A)⁻¹ :
        GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) *
      ((GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A :
        GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G)) := by
  ext i j
  rw [Matrix.map_apply, conjAction, SLRepRing.lift_universalRep]
  rfl

/-- The unit matrix acts by the identity: `f_1 = id`. -/
theorem conjAction_one : conjAction R n G 1 = AlgHom.id R (SLRepRing R n G) :=
  SLRepRing.algHom_ext fun g i j => by
    rw [conjAction, conjRep_one, SLRepRing.lift_universalRep, AlgHom.id_apply]

/-- The action law: `f_{A B} = f_A ∘ f_B`. With the conjugation the other way round,
`A j A⁻¹`, the law would read `f_{A B} = f_B ∘ f_A`. -/
theorem conjAction_mul (A B : GL (Fin n) R) :
    conjAction R n G (A * B) = (conjAction R n G A).comp (conjAction R n G B) :=
  SLRepRing.algHom_ext fun g i j => by
    rw [AlgHom.comp_apply]
    conv_rhs => rw [conjAction, SLRepRing.lift_conjAction, conjRep_conjRep]
    rfl

/-- Each `f_A` is a bijection, with inverse `f_{A⁻¹}`. -/
theorem conjAction_bijective (A : GL (Fin n) R) : Function.Bijective (conjAction R n G A) := by
  have h1 : ∀ x, conjAction R n G A⁻¹ (conjAction R n G A x) = x := fun x => by
    rw [← AlgHom.comp_apply, ← conjAction_mul, inv_mul_cancel, conjAction_one, AlgHom.id_apply]
  have h2 : ∀ x, conjAction R n G A (conjAction R n G A⁻¹ x) = x := fun x => by
    rw [← AlgHom.comp_apply, ← conjAction_mul, mul_inv_cancel, conjAction_one, AlgHom.id_apply]
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

end ConjAction

section Reduced

variable (R : Type*) [CommRing R] (n : ℕ) (G : Type*) [Group G]

/-- The coordinate ring `R[X_n(G)]` of the character variety is reduced: it has no nilpotent
element other than zero. -/
theorem isReduced_reducedCharacterRing : IsReduced (ReducedCharacterRing R n G) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- `R[X_n(G)]` is the largest reduced quotient of the ring of functions of the character scheme:
a homomorphism of algebras from the character ring to a reduced algebra factors through the
projection to `R[X_n(G)]` in exactly one way. -/
theorem existsUnique_algHom_comp_mkₐ {S : Type*} [CommRing S] [Algebra R S] [IsReduced S]
    (φ : characterRing R n G →ₐ[R] S) :
    ∃! ψ : ReducedCharacterRing R n G →ₐ[R] S,
      ψ.comp (Ideal.Quotient.mkₐ R _ :
        characterRing R n G →ₐ[R] ReducedCharacterRing R n G) = φ := by
  refine ⟨Ideal.Quotient.liftₐ _ φ fun a ha => ((mem_nilradical.1 ha).map φ).eq_zero,
    AlgHom.ext fun a => rfl, fun ψ hψ => Ideal.Quotient.algHom_ext R ?_⟩
  rw [← hψ]
  exact AlgHom.ext fun a => rfl

/-- Over `ℤ/4` the constant `2` is a function on the character scheme of every group that is not
zero, and it is zero on the character variety: there the reduced ring is a proper quotient of the
character ring. -/
theorem algebraMap_two_ne_zero_and_eq_zero :
    algebraMap (ZMod 4) (characterRing (ZMod 4) n G) 2 ≠ 0 ∧
      algebraMap (ZMod 4) (ReducedCharacterRing (ZMod 4) n G) 2 = 0 := by
  constructor
  · intro h
    have h2 := congrArg ((SLRepRing.lift (1 : G →* SL(n, ZMod 4))).comp
      (characterRing (ZMod 4) n G).val) h
    rw [AlgHom.commutes, map_zero] at h2
    exact absurd h2 (by decide)
  · change Ideal.Quotient.mk (nilradical (characterRing (ZMod 4) n G))
      (algebraMap (ZMod 4) (characterRing (ZMod 4) n G) 2) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    exact ⟨2, by rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 from by decide, map_zero]⟩

/-- A constant is a trace identity exactly when it is nilpotent: the constants that vanish on the
character variety are the nilpotent ones and no others, whatever the group. -/
theorem isSLTraceIdentity_C_iff (r : R) : IsSLTraceIdentity R n G (C r) ↔ IsNilpotent r := by
  have h : aeval (traceFunction R n G) (C r : MvPolynomial G R) =
      Ideal.Quotient.mk (nilradical (characterRing R n G))
        (algebraMap R (characterRing R n G) r) := by
    rw [aeval_C]
    rfl
  rw [IsSLTraceIdentity, h, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
  refine ⟨fun hr => ?_, fun hr => hr.map (algebraMap R (characterRing R n G))⟩
  have h1 := hr.map ((SLRepRing.lift (1 : G →* SL(n, R))).comp (characterRing R n G).val)
  rwa [AlgHom.commutes] at h1

/-- A scalar is zero in the coordinate ring of the character variety exactly when it is
nilpotent: the nilpotent functions are divided out and no others, whether or not the ring of
scalars is Jacobson. -/
theorem algebraMap_reducedCharacterRing_eq_zero_iff (r : R) :
    algebraMap R (ReducedCharacterRing R n G) r = 0 ↔ IsNilpotent r := by
  rw [← isSLTraceIdentity_C_iff R n G r, IsSLTraceIdentity, aeval_C]

/-- Over the power series `ℚ⟦X⟧` the scalar `X`, which lies in the Jacobson radical and is not
nilpotent, stays non-zero in the coordinate ring of the character variety of every group. -/
theorem algebraMap_powerSeries_X_ne_zero :
    algebraMap (PowerSeries ℚ) (ReducedCharacterRing (PowerSeries ℚ) n G) PowerSeries.X ≠ 0 :=
  fun h => PowerSeries.X_ne_zero
    ((algebraMap_reducedCharacterRing_eq_zero_iff (PowerSeries ℚ) n G PowerSeries.X).1 h).eq_zero

universe w in
/-- For the trivial group every function on the character scheme is a constant. -/
theorem characterRing.algebraMap_surjective_punit :
    Function.Surjective (algebraMap R (characterRing R n PUnit.{w + 1})) := fun x => by
  obtain ⟨r, hr⟩ := (SLRepRing.algebraMap_bijective_punit (R := R) (n := n)).2 x
  exact ⟨r, Subtype.ext hr⟩

universe w in
/-- Value for the trivial group: the coordinate ring of the character variety of the trivial
group over `R` is `R` divided by its nilradical, so that the variety is a point with the reduced
structure also when `R` has nilpotent elements. -/
theorem nonempty_algEquiv_reducedCharacterRing_punit :
    Nonempty (ReducedCharacterRing R n PUnit.{w + 1} ≃ₐ[R] R ⧸ nilradical R) := by
  have : IsReduced (R ⧸ nilradical R) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  have hs : Function.Surjective (algebraMap R (ReducedCharacterRing R n PUnit.{w + 1})) :=
    fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨r, rfl⟩ := characterRing.algebraMap_surjective_punit R n x
      exact ⟨r, rfl⟩
  let f₀ : characterRing R n PUnit.{w + 1} →ₐ[R] R ⧸ nilradical R :=
    (Algebra.ofId R (R ⧸ nilradical R)).comp
      ((SLRepRing.lift (1 : PUnit.{w + 1} →* SL(n, R))).comp (characterRing R n PUnit.{w + 1}).val)
  let f : ReducedCharacterRing R n PUnit.{w + 1} →ₐ[R] R ⧸ nilradical R :=
    Ideal.Quotient.liftₐ _ f₀ fun a ha => ((mem_nilradical.1 ha).map f₀).eq_zero
  have hg : ∀ a ∈ nilradical R, Algebra.ofId R (ReducedCharacterRing R n PUnit.{w + 1}) a = 0 :=
    fun a ha => by
      change Ideal.Quotient.mk (nilradical (characterRing R n PUnit.{w + 1}))
        (algebraMap R (characterRing R n PUnit.{w + 1}) a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
      exact (mem_nilradical.1 ha).map (algebraMap R (characterRing R n PUnit.{w + 1}))
  let g : R ⧸ nilradical R →ₐ[R] ReducedCharacterRing R n PUnit.{w + 1} :=
    Ideal.Quotient.liftₐ _ (Algebra.ofId R _) hg
  refine ⟨AlgEquiv.ofAlgHom f g (Ideal.Quotient.algHom_ext R (AlgHom.ext fun r => ?_))
    (AlgHom.ext fun y => ?_)⟩
  · change f (g (algebraMap R _ r)) = algebraMap R _ r
    rw [AlgHom.commutes, AlgHom.commutes]
  · obtain ⟨r, rfl⟩ := hs y
    change g (f (algebraMap R _ r)) = algebraMap R _ r
    rw [AlgHom.commutes, AlgHom.commutes]

end Reduced

end Skein

namespace Skein.SlnVarietySanity

universe u

open AlgebraicGeometry CategoryTheory
open scoped MatrixGroups

variable (R : Type u) [CommRing R] (n : ℕ) (G : Type u) [Group G]

/-- The morphism from the representation variety `Spec Rep_n^R(G)` to the character variety
`X_n(G)` induced by the inclusion of the invariant ring. -/
def quotientMap : Spec (CommRingCat.of (SLRepRing R n G)) ⟶ slnCharacterVariety R n G :=
  Spec.map (CommRingCat.ofHom (characterRing R n G).val.toRingHom)

/-- The action of `A ∈ GL_n(R)` on the representation variety. -/
def conjSpec (A : GL (Fin n) R) :
    Spec (CommRingCat.of (SLRepRing R n G)) ⟶ Spec (CommRingCat.of (SLRepRing R n G)) :=
  Spec.map (CommRingCat.ofHom (conjAction R n G A).toRingHom)

/-- The quotient morphism is constant on the orbits of `GL_n(R)`. -/
theorem conjSpec_comp_quotientMap (A : GL (Fin n) R) :
    conjSpec R n G A ≫ quotientMap R n G = quotientMap R n G := by
  refine (Spec.map_comp (CommRingCat.ofHom (characterRing R n G).val.toRingHom)
    (CommRingCat.ofHom (conjAction R n G A).toRingHom)).symm.trans (congrArg Spec.map ?_)
  ext x
  exact (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 x.2 A)

/-- Characterisation: `X_n(G)` is the quotient of the representation variety by `GL_n(R)` among
affine schemes: an invariant morphism to an affine scheme factors uniquely through it. -/
theorem quotientMap_universal (S : CommRingCat.{u})
    (g : Spec (CommRingCat.of (SLRepRing R n G)) ⟶ Spec S)
    (hg : ∀ A : GL (Fin n) R, conjSpec R n G A ≫ g = g) :
    ∃! h : slnCharacterVariety R n G ⟶ Spec S, quotientMap R n G ≫ h = g := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = g := ⟨Spec.preimage g, Spec.map_preimage g⟩
  have hψ : ∀ (A : GL (Fin n) R) (s : S), conjAction R n G A (ψ.hom s) = ψ.hom s := fun A s =>
    congrArg (fun f : S ⟶ CommRingCat.of (SLRepRing R n G) => f.hom s)
      (Spec.map_injective ((Spec.map_comp ψ
        (CommRingCat.ofHom (conjAction R n G A).toRingHom)).trans (hg A)))
  let ψ' : S →+* characterRing R n G := ψ.hom.codRestrict (characterRing R n G) fun s =>
    Algebra.mem_iInf.2 fun A => (AlgHom.mem_equalizer _ _ _).2 (hψ A s)
  have key : ∀ χ : S ⟶ CommRingCat.of (characterRing R n G),
      quotientMap R n G ≫ Spec.map χ = Spec.map ψ ↔ χ = CommRingCat.ofHom ψ' := fun χ => by
    rw [show quotientMap R n G ≫ Spec.map χ =
      Spec.map (χ ≫ CommRingCat.ofHom (characterRing R n G).val.toRingHom) from
        (Spec.map_comp _ _).symm]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · ext s
      have h1 : ((χ.hom s : characterRing R n G) : SLRepRing R n G) = ψ.hom s :=
        congrArg (fun f : S ⟶ CommRingCat.of (SLRepRing R n G) => f.hom s)
          (Spec.map_injective h)
      exact h1
    · rw [h]
      rfl
  refine ⟨Spec.map (CommRingCat.ofHom ψ'), (key _).2 rfl, fun h' hh' => ?_⟩
  obtain ⟨χ, rfl⟩ : ∃ χ : S ⟶ CommRingCat.of (characterRing R n G), Spec.map χ = h' :=
    ⟨Spec.preimage h', Spec.map_preimage h'⟩
  rw [(key χ).1 hh']

/-- The character variety is an affine scheme. -/
theorem isAffine_slnCharacterVariety : IsAffine (slnCharacterVariety R n G) := by
  unfold slnCharacterVariety
  infer_instance

/-- Value for the trivial group: `X_n(1) = Spec R`. -/
theorem slnCharacterVariety_punit :
    Nonempty (slnCharacterVariety R n PUnit.{u + 1} ≅ Spec (CommRingCat.of R)) := by
  have hbij : Function.Bijective (algebraMap R (characterRing R n PUnit.{u + 1})) := by
    refine ⟨fun a b hab => (SLRepRing.algebraMap_bijective_punit (R := R) (n := n)).1
      (congrArg Subtype.val hab), fun x => ?_⟩
    obtain ⟨c, hc⟩ := (SLRepRing.algebraMap_bijective_punit (R := R) (n := n)).2 x.1
    exact ⟨c, Subtype.ext hc⟩
  exact ⟨Scheme.Spec.mapIso (RingEquiv.ofBijective _ hbij).toCommRingCatIso.op⟩

/-- A ring in which every element is a scalar from a field has exactly one prime ideal. -/
theorem subsingleton_primeSpectrum_of_bot {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (S : Subalgebra K A) (hS : S = ⊥) : Subsingleton (PrimeSpectrum S) := by
  subst hS
  have hbot : ∀ P : PrimeSpectrum (⊥ : Subalgebra K A), P.asIdeal = ⊥ := fun P => by
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 x.2
    obtain rfl : x = algebraMap K (⊥ : Subalgebra K A) c := Subtype.ext hc.symm
    rcases eq_or_ne c 0 with rfl | hc0
    · rw [map_zero]; exact Submodule.zero_mem _
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hx ((IsUnit.mk0 c hc0).map _)) P.isPrime.ne_top
  exact ⟨fun P P' => PrimeSpectrum.ext (by rw [hbot, hbot])⟩

/-- The character variety is smaller than the representation variety: over an infinite field of
characteristic two the character variety of the group of order two is a single point (every
representation `-1 ↦ M`, `M² = 1`, is unipotent, and all nontrivial ones are conjugate and
degenerate to the trivial one), while the representation variety is a quadric cone. -/
theorem subsingleton_slnCharacterVariety_units_int (K : Type) [Field K] [CharP K 2] [Infinite K] :
    Subsingleton (slnCharacterVariety K 2 ℤˣ) :=
  subsingleton_primeSpectrum_of_bot _ (characterRing_units_int_eq_bot K)

/-- The trivial and the tautological representation of `SL₂(ℚ)` have different images in the
character variety: traces separate points. -/
theorem lift_one_comp_quotientMap_ne :
    Spec.map (CommRingCat.ofHom (SLRepRing.lift (1 : SL(2, ℚ) →* SL(2, ℚ))).toRingHom) ≫
        quotientMap ℚ 2 SL(2, ℚ) ≠
      Spec.map (CommRingCat.ofHom (SLRepRing.lift (MonoidHom.id SL(2, ℚ))).toRingHom) ≫
        quotientMap ℚ 2 SL(2, ℚ) := by
  intro h
  have h1 := Spec.map_injective (((Spec.map_comp _ _).trans h).trans (Spec.map_comp _ _).symm)
  have h2 := congrArg (fun f : CommRingCat.of (characterRing ℚ 2 SL(2, ℚ)) ⟶ CommRingCat.of ℚ =>
    f.hom (characterTrace ℚ 2 SL(2, ℚ) diagSL)) h1
  change SLRepRing.lift (1 : SL(2, ℚ) →* SL(2, ℚ))
      (characterTrace ℚ 2 SL(2, ℚ) diagSL : SLRepRing ℚ 2 SL(2, ℚ)) =
    SLRepRing.lift (MonoidHom.id SL(2, ℚ))
      (characterTrace ℚ 2 SL(2, ℚ) diagSL : SLRepRing ℚ 2 SL(2, ℚ)) at h2
  rw [SLRepRing.lift_characterTrace, SLRepRing.lift_characterTrace] at h2
  change (1 : Matrix (Fin 2) (Fin 2) ℚ).trace =
    (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ).trace at h2
  norm_num [Matrix.trace_fin_two] at h2

/-- The character variety of `SL₂(ℚ)` over `ℚ` has more than one point. -/
theorem nontrivial_slnCharacterVariety : Nontrivial (slnCharacterVariety ℚ 2 SL(2, ℚ)) := by
  have key : ∀ ρ : SL(2, ℚ) →* SL(2, ℚ),
      (RingHom.ker ((SLRepRing.lift ρ).comp (characterRing ℚ 2 SL(2, ℚ)).val)).IsPrime :=
    fun ρ => RingHom.ker_isPrime _
  refine ⟨⟨(⟨_, key 1⟩ : PrimeSpectrum (characterRing ℚ 2 SL(2, ℚ))), ⟨_, key (MonoidHom.id _)⟩,
    fun h => ?_⟩⟩
  have hmem : characterTrace ℚ 2 SL(2, ℚ) diagSL - algebraMap ℚ _ 2 ∈
      RingHom.ker ((SLRepRing.lift (1 : SL(2, ℚ) →* SL(2, ℚ))).comp
        (characterRing ℚ 2 SL(2, ℚ)).val) := by
    simp only [RingHom.mem_ker, map_sub, AlgHom.comp_apply, Subalgebra.coe_val,
      SLRepRing.lift_characterTrace, AlgHom.commutes]
    norm_num
  have h' : RingHom.ker ((SLRepRing.lift (1 : SL(2, ℚ) →* SL(2, ℚ))).comp
      (characterRing ℚ 2 SL(2, ℚ)).val) = RingHom.ker ((SLRepRing.lift
        (MonoidHom.id SL(2, ℚ))).comp (characterRing ℚ 2 SL(2, ℚ)).val) :=
    congrArg PrimeSpectrum.asIdeal h
  rw [h'] at hmem
  simp only [RingHom.mem_ker, map_sub, AlgHom.comp_apply, Subalgebra.coe_val,
    SLRepRing.lift_characterTrace, AlgHom.commutes] at hmem
  change (!![2, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℚ).trace - algebraMap ℚ ℚ 2 = 0 at hmem
  norm_num [Matrix.trace_fin_two] at hmem

end Skein.SlnVarietySanity

namespace Skein

section UniversalProperty

variable {R : Type*} [CommRing R] {n : ℕ} {G : Type*} [Group G]

/-- The equation by which the source defines `h_ρ`: `SL_n(h_ρ) ∘ j_{G,n} = ρ`, where `SL_n(h_ρ)`
applies `h_ρ` to each entry of a matrix. -/
theorem SLRepRing.map_lift_comp_universalRep {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) :
    (SpecialLinearGroup.map (SLRepRing.lift (R := R) ρ : SLRepRing R n G →+* S)).comp
      (universalRep R n G) = ρ :=
  MonoidHom.ext fun g => Subtype.ext <| Matrix.ext fun i j => SLRepRing.lift_universalRep ρ g i j

/-- The universal property as the source states it: for a commutative `R`-algebra `S` and a
homomorphism `ρ : G → SL_n(S)` there is exactly one homomorphism of `R`-algebras
`h : Rep_n^R(G) → S` with `SL_n(h) ∘ j_{G,n} = ρ`. -/
theorem SLRepRing.existsUnique_map_comp_universalRep {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) :
    ∃! h : SLRepRing R n G →ₐ[R] S,
      (SpecialLinearGroup.map (h : SLRepRing R n G →+* S)).comp (universalRep R n G) = ρ := by
  refine ⟨SLRepRing.lift ρ, SLRepRing.map_lift_comp_universalRep ρ,
    fun h hh => SLRepRing.algHom_ext fun g i j => ?_⟩
  rw [SLRepRing.lift_universalRep, ← hh]
  rfl

/-- The universal representation corresponds to the identity of `Rep_n^R(G)`: the homomorphism
`h_j` that it induces is the identity map. -/
theorem SLRepRing.lift_universalRep_self :
    SLRepRing.lift (universalRep R n G) = AlgHom.id R (SLRepRing R n G) :=
  SLRepRing.algHom_ext fun g i j => by rw [SLRepRing.lift_universalRep, AlgHom.id_apply]

/-- The universal representation is faithful as soon as `G` has some faithful representation of
degree `n` over a commutative `R`-algebra, because every representation is a specialisation of
it. -/
theorem universalRep_injective_of_injective {S : Type*} [CommRing S] [Algebra R S]
    (ρ : G →* SL(n, S)) (hρ : Function.Injective ρ) :
    Function.Injective (universalRep R n G) := by
  obtain ⟨h, hh, -⟩ := SLRepRing.existsUnique_map_comp_universalRep (R := R) ρ
  rw [← hh, MonoidHom.coe_comp] at hρ
  exact Function.Injective.of_comp hρ

/-- The entries of the matrices `j_{G,n}(g)` generate `Rep_n^R(G)` as an `R`-algebra. -/
theorem SLRepRing.adjoin_entries_universalRep :
    Algebra.adjoin R {x : SLRepRing R n G | ∃ g i j,
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j = x} = ⊤ := by
  have h1 : {x : SLRepRing R n G | ∃ g i j,
      (universalRep R n G g : Matrix (Fin n) (Fin n) (SLRepRing R n G)) i j = x} =
      (Ideal.Quotient.mkₐ R (slRepIdeal R n G)) '' Set.range X := by
    ext x
    constructor
    · rintro ⟨g, i, j, rfl⟩
      exact ⟨X (g, i, j), ⟨(g, i, j), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨g, i, j⟩, rfl⟩, rfl⟩
      exact ⟨g, i, j, rfl⟩
  rw [h1, ← AlgHom.map_adjoin, MvPolynomial.adjoin_range_X, Algebra.map_top,
    AlgHom.range_eq_top]
  exact Ideal.Quotient.mkₐ_surjective R _

end UniversalProperty

section InfiniteCyclic

/-- The representation `k ↦ [[1, k], [0, 1]]` of the infinite cyclic group in
`SL₂(ℤ)`. -/
def shearRep : Multiplicative ℤ →* SL(2, ℤ) :=
  MonoidHom.mk' (fun k => ⟨!![1, k.toAdd; 0, 1], by simp [det_fin_two]⟩) fun a b =>
    Subtype.ext <| by
      change !![1, (a * b).toAdd; 0, 1] = !![1, a.toAdd; 0, 1] * !![1, b.toAdd; 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- The shear representation is faithful. -/
theorem shearRep_injective : Function.Injective shearRep := fun a b h => by
  have h1 := congrArg (fun M : SL(2, ℤ) => (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
  exact Multiplicative.toAdd.injective h1

/-- Example: the universal `SL₂`-representation of the infinite cyclic group over `ℤ` is
faithful. -/
theorem universalRep_int_injective :
    Function.Injective (universalRep ℤ 2 (Multiplicative ℤ)) :=
  universalRep_injective_of_injective shearRep shearRep_injective

/-- Value: the matrix of the generator `t` of the infinite cyclic group is not the unit
matrix. -/
theorem universalRep_int_ofAdd_one_ne_one :
    universalRep ℤ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) ≠ 1 := fun h =>
  absurd (universalRep_int_injective (h.trans (map_one _).symm)) (by decide)

/-- Value: at the shear representation the upper right entry of the matrix `j(t)` of the
generator takes the value `1` and the lower left entry the value `0`. -/
theorem lift_shearRep_universalRep_ofAdd_one :
    SLRepRing.lift shearRep ((universalRep ℤ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) :
        Matrix (Fin 2) (Fin 2) (SLRepRing ℤ 2 (Multiplicative ℤ))) 0 1) = 1 ∧
      SLRepRing.lift shearRep ((universalRep ℤ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) :
        Matrix (Fin 2) (Fin 2) (SLRepRing ℤ 2 (Multiplicative ℤ))) 1 0) = 0 := by
  rw [SLRepRing.lift_universalRep, SLRepRing.lift_universalRep]
  exact ⟨rfl, rfl⟩

end InfiniteCyclic

section CharacterPoints

variable {π : Type*} [Group π]

/-- Two representations define the same point of the character variety exactly when every
invariant function of representations takes the same value at them. -/
theorem pointOf_eq_iff (ρ σ : π →* SL(2, ℂ)) :
    sl2CharacterVariety.mk ρ = sl2CharacterVariety.mk σ ↔
      ∀ f ∈ characterRing ℂ 2 π, SLRepRing.lift ρ f = SLRepRing.lift σ f := by
  constructor
  · intro h f hf
    have hmem : (⟨f, hf⟩ : characterRing ℂ 2 π) - algebraMap ℂ _ (SLRepRing.lift ρ f) ∈
        (sl2CharacterVariety.mk ρ).asIdeal := by
      simp only [sl2CharacterVariety.mk, RingHom.mem_ker, map_sub, AlgHom.comp_apply,
        Subalgebra.coe_val, AlgHom.commutes]
      exact sub_self _
    rw [h] at hmem
    simp only [sl2CharacterVariety.mk, RingHom.mem_ker, map_sub, AlgHom.comp_apply,
      Subalgebra.coe_val, AlgHom.commutes] at hmem
    exact (sub_eq_zero.1 hmem).symm
  · intro h
    refine MaximalSpectrum.ext (Ideal.ext fun x => ?_)
    simp only [sl2CharacterVariety.mk, RingHom.mem_ker, AlgHom.comp_apply, Subalgebra.coe_val,
      h x x.2]

/-- Representations that define the same point of the character variety have the same
character. -/
theorem trace_eq_of_pointOf_eq {ρ σ : π →* SL(2, ℂ)}
    (h : sl2CharacterVariety.mk ρ = sl2CharacterVariety.mk σ) (g : π) :
    (ρ g : Matrix (Fin 2) (Fin 2) ℂ).trace = (σ g : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  rw [← SLRepRing.lift_characterTrace (R := ℂ) ρ, ← SLRepRing.lift_characterTrace (R := ℂ) σ]
  exact (pointOf_eq_iff ρ σ).1 h _ (characterTrace ℂ 2 π g).2

/-- The points of the character variety are closed points: a point whose ideal is contained in
the ideal of a second point is that point. -/
theorem sl2CharacterVariety_eq_of_asIdeal_le {x y : sl2CharacterVariety π}
    (h : x.asIdeal ≤ y.asIdeal) : x = y :=
  MaximalSpectrum.ext (x.isMaximal.eq_of_le y.isMaximal.ne_top h)

end CharacterPoints

section OrderTwo

/-- The sign representation `u ↦ u • 1` of the group `ℤˣ = {1, -1}` of order two in
`SL₂(ℂ)`; it sends the generator `-1` to the matrix `-1`. -/
def signRep : ℤˣ →* SL(2, ℂ) :=
  MonoidHom.mk' (fun u => ⟨((u : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
      rw [det_smul, det_one, mul_one, Fintype.card_fin]
      rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num⟩)
    fun a b => Subtype.ext <| by
      change (((a * b : ℤˣ) : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (((a : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (((b : ℤ) : ℂ) • 1)
      rw [smul_mul_smul_comm, one_mul, Units.val_mul, Int.cast_mul]

/-- Over a complex algebra, `4 * x = 0` forces `x = 0`. -/
theorem eq_zero_of_four_mul {A : Type*} [CommRing A] [Algebra ℂ A] {x : A} (h : 4 * x = 0) :
    x = 0 := by
  have h4 : algebraMap ℂ A (1 / 4) * (4 * x) = x := by
    rw [← mul_assoc, show (4 : A) = algebraMap ℂ A 4 from (map_ofNat _ 4).symm, ← map_mul]
    norm_num
  rw [← h4, h, mul_zero]

/-- In the representation ring of the group of order two the trace `t` of the matrix of the
generator satisfies `t² = 4`, and this matrix is the scalar matrix `t/2`: its diagonal entries
are `t/2` and its other entries vanish. -/
theorem universalRep_intUnits_neg_one :
    (universalRep ℂ 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 ℤˣ)).trace ^ 2 = 4 ∧
      ∀ i j, (universalRep ℂ 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 ℤˣ)) i j =
        if i = j then algebraMap ℂ _ (1 / 2) *
          (universalRep ℂ 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 ℤˣ)).trace else 0 := by
  set M := (universalRep ℂ 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 ℤˣ)) with hM
  have hsq : M * M = 1 := by
    rw [hM, ← SpecialLinearGroup.coe_mul, ← map_mul]
    simp
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← det_fin_two, hM, SpecialLinearGroup.det_coe]
  have h00 := congrFun (congrFun hsq 0) 0
  have h01 := congrFun (congrFun hsq 0) 1
  have h10 := congrFun (congrFun hsq 1) 0
  have h11 := congrFun (congrFun hsq 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, Fin.reduceEq, not_false_eq_true] at h00 h01 h10 h11
  have ht : (M 0 0 + M 1 1) ^ 2 = 4 := by linear_combination h00 + h11 + 2 * hdet
  have hb : M 0 1 = 0 :=
    eq_zero_of_four_mul (by linear_combination (M 0 0 + M 1 1) * h01 - M 0 1 * ht)
  have hc : M 1 0 = 0 :=
    eq_zero_of_four_mul (by linear_combination (M 0 0 + M 1 1) * h10 - M 1 0 * ht)
  have had : M 0 0 - M 1 1 = 0 :=
    eq_zero_of_four_mul (by
      linear_combination (M 0 0 + M 1 1) * h00 - (M 0 0 + M 1 1) * h11
        - (M 0 0 - M 1 1) * ht)
  have hhalf : ∀ x : SLRepRing ℂ 2 ℤˣ, algebraMap ℂ _ (1 / 2) * (x + x) = x := fun x => by
    rw [← two_mul, ← mul_assoc,
      show (2 : SLRepRing ℂ 2 ℤˣ) = algebraMap ℂ _ 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num
  rw [trace_fin_two]
  refine ⟨ht, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · simpa [sub_eq_zero.1 had] using (hhalf (M 1 1)).symm
  · simpa using hb
  · simpa using hc
  · simpa [sub_eq_zero.1 had] using (hhalf (M 1 1)).symm

/-- Every element of the representation ring of the group of order two is `α + β t` with
complex numbers `α`, `β`, where `t` is the trace of the matrix of the generator. -/
theorem SLRepRing.exists_eq_add_mul_trace_intUnits (x : SLRepRing ℂ 2 ℤˣ) :
    ∃ α β : ℂ, x = algebraMap ℂ _ α + algebraMap ℂ _ β *
      (universalRep ℂ 2 ℤˣ (-1) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 ℤˣ)).trace := by
  have hx : x ∈ Algebra.adjoin ℂ {x : SLRepRing ℂ 2 ℤˣ | ∃ g i j,
      (universalRep ℂ 2 ℤˣ g : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 ℤˣ)) i j = x} := by
    rw [SLRepRing.adjoin_entries_universalRep]
    exact Algebra.mem_top
  obtain ⟨ht, hM⟩ := universalRep_intUnits_neg_one
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, i, j, rfl⟩ := hx
    rcases Int.units_eq_one_or g with rfl | rfl
    · by_cases hij : i = j
      · exact ⟨1, 0, by simp [hij]⟩
      · exact ⟨0, 0, by simp [hij]⟩
    · by_cases hij : i = j
      · exact ⟨0, 1 / 2, by rw [hM, if_pos hij]; simp⟩
      · exact ⟨0, 0, by rw [hM, if_neg hij]; simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨α, β, rfl⟩ := hx
    obtain ⟨α', β', rfl⟩ := hy
    exact ⟨α + α', β + β', by simp only [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨α, β, rfl⟩ := hx
    obtain ⟨α', β', rfl⟩ := hy
    exact ⟨α * α' + 4 * (β * β'), α * β' + α' * β, by
      simp only [map_add, map_mul, map_ofNat]
      linear_combination (algebraMap ℂ _ β * algebraMap ℂ _ β') * ht⟩

/-- The value of an invariant function at a representation of the group of order two is
determined by the trace of the generator: with `f = α + β t`, it is `α + β Tr ρ(-1)`. -/
theorem exists_lift_eq_add_mul_trace_intUnits (f : characterRing ℂ 2 ℤˣ) :
    ∃ α β : ℂ, f = algebraMap ℂ _ α + algebraMap ℂ _ β * characterTrace ℂ 2 ℤˣ (-1) ∧
      ∀ ρ : ℤˣ →* SL(2, ℂ), SLRepRing.lift ρ (f : SLRepRing ℂ 2 ℤˣ) =
        α + β * (ρ (-1) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  obtain ⟨α, β, hαβ⟩ := SLRepRing.exists_eq_add_mul_trace_intUnits (f : SLRepRing ℂ 2 ℤˣ)
  refine ⟨α, β, Subtype.ext hαβ, fun ρ => ?_⟩
  rw [hαβ, map_add, map_mul, AlgHom.commutes, AlgHom.commutes]
  congr 2
  exact SLRepRing.lift_characterTrace ρ (-1)

/-- The trace criterion of the source on the group of order two: two representations define the
same point of the character variety exactly when their characters agree. -/
theorem pointOf_eq_iff_trace_eq_intUnits (ρ σ : ℤˣ →* SL(2, ℂ)) :
    sl2CharacterVariety.mk ρ = sl2CharacterVariety.mk σ ↔
      ∀ u, (ρ u : Matrix (Fin 2) (Fin 2) ℂ).trace = (σ u : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  refine ⟨fun h u => trace_eq_of_pointOf_eq h u, fun h => (pointOf_eq_iff ρ σ).2 fun f hf => ?_⟩
  obtain ⟨α, β, -, hval⟩ := exists_lift_eq_add_mul_trace_intUnits ⟨f, hf⟩
  rw [hval ρ, hval σ, h (-1)]

/-- Every point of the character variety of the group of order two is the point of a
representation: a point at which the trace of the generator takes the value `Tr ρ(-1)` is the
point of `ρ`. -/
theorem eq_pointOf_of_trace_sub_mem_intUnits (x : sl2CharacterVariety ℤˣ) (ρ : ℤˣ →* SL(2, ℂ))
    (h : characterTrace ℂ 2 ℤˣ (-1) -
      algebraMap ℂ _ (ρ (-1) : Matrix (Fin 2) (Fin 2) ℂ).trace ∈ x.asIdeal) :
    x = sl2CharacterVariety.mk ρ := by
  refine (sl2CharacterVariety_eq_of_asIdeal_le fun f hf => ?_).symm
  obtain ⟨α, β, hf', hval⟩ := exists_lift_eq_add_mul_trace_intUnits f
  have h0 : α + β * (ρ (-1) : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := by
    rw [← hval ρ]
    simpa only [sl2CharacterVariety.mk, RingHom.mem_ker, AlgHom.comp_apply,
      Subalgebra.coe_val] using hf
  have hf'' : f = algebraMap ℂ _ β * (characterTrace ℂ 2 ℤˣ (-1) -
      algebraMap ℂ _ (ρ (-1) : Matrix (Fin 2) (Fin 2) ℂ).trace) := by
    rw [hf', mul_sub, ← map_mul, eq_neg_of_add_eq_zero_left h0, map_neg]
    ring
  rw [hf'']
  exact Ideal.mul_mem_left _ _ h

/-- Value: the character variety of the group of order two consists of the points of the trivial
representation and of the sign representation. -/
theorem sl2CharacterVariety_intUnits (x : sl2CharacterVariety ℤˣ) :
    x = sl2CharacterVariety.mk 1 ∨ x = sl2CharacterVariety.mk signRep := by
  have hmul : (characterTrace ℂ 2 ℤˣ (-1) - algebraMap ℂ _ 2) *
      (characterTrace ℂ 2 ℤˣ (-1) - algebraMap ℂ _ (-2)) ∈ x.asIdeal := by
    have h4 : characterTrace ℂ 2 ℤˣ (-1) ^ 2 = 4 := Subtype.ext universalRep_intUnits_neg_one.1
    have h0 : (characterTrace ℂ 2 ℤˣ (-1) - algebraMap ℂ _ 2) *
        (characterTrace ℂ 2 ℤˣ (-1) - algebraMap ℂ _ (-2)) = 0 := by
      rw [map_neg, map_ofNat]
      linear_combination h4
    rw [h0]
    exact zero_mem _
  rcases x.isMaximal.isPrime.mem_or_mem hmul with h | h
  · refine Or.inl (eq_pointOf_of_trace_sub_mem_intUnits x 1 ?_)
    rwa [show ((1 : ℤˣ →* SL(2, ℂ)) (-1) : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 by simp]
  · refine Or.inr (eq_pointOf_of_trace_sub_mem_intUnits x signRep ?_)
    rwa [show (signRep (-1) : Matrix (Fin 2) (Fin 2) ℂ).trace = -2 by
      change ((((-1 : ℤˣ) : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = -2
      simp]

/-- Value: the two points of the character variety of the group of order two are distinct, the
generator having trace `2` in the trivial representation and `-2` in the sign representation. -/
theorem pointOf_one_ne_pointOf_signRep :
    sl2CharacterVariety.mk (1 : ℤˣ →* SL(2, ℂ)) ≠ sl2CharacterVariety.mk signRep :=
  pointOf_one_ne_of_trace_ne signRep (-1) (by
    change ((((-1 : ℤˣ) : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace ≠ 2
    simp
    norm_num)

/-- Value: the character variety of the group of order two has exactly two points. -/
theorem card_sl2CharacterVariety_intUnits : Nat.card (sl2CharacterVariety ℤˣ) = 2 :=
  Nat.card_eq_two_iff.2 ⟨_, _, pointOf_one_ne_pointOf_signRep,
    Set.eq_univ_of_forall fun x => by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using sl2CharacterVariety_intUnits x⟩

end OrderTwo

section Unipotent

/-- The representation `k ↦ [[1, k s], [0, 1]]` of the infinite cyclic group over a
commutative ring, for an element `s` of the ring. -/
def shearRepOf {S : Type*} [CommRing S] (s : S) : Multiplicative ℤ →* SL(2, S) :=
  MonoidHom.mk' (fun k => ⟨!![1, k.toAdd • s; 0, 1], by simp [det_fin_two]⟩) fun a b =>
    Subtype.ext <| by
      change !![1, (a * b).toAdd • s; 0, 1] = !![1, a.toAdd • s; 0, 1] * !![1, b.toAdd • s; 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, add_smul, add_comm]

/-- The value of a function of representations at `k ↦ [[1, k s], [0, 1]]` is a
polynomial in `s`. -/
theorem lift_shearRepOf_eq_eval (s : ℂ) (x : SLRepRing ℂ 2 (Multiplicative ℤ)) :
    SLRepRing.lift (shearRepOf s) x =
      (SLRepRing.lift (shearRepOf (Polynomial.X : Polynomial ℂ)) x).eval s := by
  refine DFunLike.congr_fun (SLRepRing.algHom_ext (f := SLRepRing.lift (shearRepOf s))
    (f' := (Polynomial.aeval s).comp (SLRepRing.lift (shearRepOf (Polynomial.X : Polynomial ℂ))))
    fun g i j => ?_) x
  rw [AlgHom.comp_apply, SLRepRing.lift_universalRep, SLRepRing.lift_universalRep]
  change (!![1, g.toAdd • s; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) i j = Polynomial.aeval s
    ((!![1, g.toAdd • (Polynomial.X : Polynomial ℂ); 0, 1] :
      Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) i j)
  fin_cases i <;> fin_cases j <;> simp

/-- For `s ≠ 0` the representation `k ↦ [[1, k s], [0, 1]]` is conjugate to
`k ↦ [[1, k], [0, 1]]` by `diag(1, s)`, so an invariant function takes the same value at
both. -/
theorem lift_shearRepOf_eq_of_ne_zero {s : ℂ} (hs : s ≠ 0) {f : SLRepRing ℂ 2 (Multiplicative ℤ)}
    (hf : f ∈ characterRing ℂ 2 (Multiplicative ℤ)) :
    SLRepRing.lift (shearRepOf s) f = SLRepRing.lift (shearRepOf (1 : ℂ)) f := by
  let A : GL (Fin 2) ℂ := ⟨!![1, 0; 0, s], !![1, 0; 0, s⁻¹],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs]⟩
  have hA : SLRepRing.lift (conjRep A (shearRepOf (1 : ℂ))) = SLRepRing.lift (shearRepOf s) :=
    SLRepRing.algHom_ext fun g i j => by
      rw [SLRepRing.lift_universalRep (R := ℂ), SLRepRing.lift_universalRep (R := ℂ)]
      change (!![1, 0; 0, s⁻¹] * !![1, g.toAdd • (1 : ℂ); 0, 1] * !![1, 0; 0, s] :
        Matrix (Fin 2) (Fin 2) ℂ) i j = (!![1, g.toAdd • s; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs]
  rw [← hA, ← SLRepRing.lift_conjAction,
    (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hf A), AlgHom.id_apply]

/-- The character variety identifies representations that are not conjugate but have the same
character: the unipotent representation `k ↦ [[1, k], [0, 1]]` of the infinite cyclic group
defines the point of the trivial representation. -/
theorem pointOf_shearRepOf_one :
    sl2CharacterVariety.mk (shearRepOf (1 : ℂ)) = sl2CharacterVariety.mk 1 := by
  refine (pointOf_eq_iff _ _).2 fun f hf => ?_
  set P := SLRepRing.lift (shearRepOf (Polynomial.X : Polynomial ℂ)) f with hP
  have h1 : ∀ s : ℂ, s ∈ ({0}ᶜ : Set ℂ) → (P - Polynomial.C (P.eval 1)).IsRoot s := fun s hs => by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, hP,
      ← lift_shearRepOf_eq_eval, ← lift_shearRepOf_eq_eval, lift_shearRepOf_eq_of_ne_zero hs hf,
      sub_self]
  have h2 : P - Polynomial.C (P.eval 1) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono h1)
  have h3 : P.eval 0 = P.eval 1 := by
    have := congrArg (Polynomial.eval 0) h2
    simpa [sub_eq_zero] using this
  have h0 : shearRepOf (0 : ℂ) = 1 := MonoidHom.ext fun k => Subtype.ext <| by
    change !![1, k.toAdd • (0 : ℂ); 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [lift_shearRepOf_eq_eval 1, ← hP, ← h3, hP, ← lift_shearRepOf_eq_eval 0, h0]

/-- The unipotent representation `k ↦ [[1, k], [0, 1]]` is not conjugate to the trivial
representation, whose conjugates are all trivial. -/
theorem shearRepOf_one_ne_conjRep_one (A : GL (Fin 2) ℂ) :
    shearRepOf (1 : ℂ) ≠ conjRep A 1 := fun h => by
  have h1 := congrArg (fun ρ : Multiplicative ℤ →* SL(2, ℂ) =>
    ((ρ (Multiplicative.ofAdd 1) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  have h2 : ((conjRep A (1 : Multiplicative ℤ →* SL(2, ℂ)) (Multiplicative.ofAdd 1) : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    change (((GeneralLinearGroup.map (algebraMap ℂ ℂ) A)⁻¹ : GL (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) * ((1 : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((GeneralLinearGroup.map (algebraMap ℂ ℂ) A : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = 1
    rw [SpecialLinearGroup.coe_one, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [h2] at h1
  change (!![1, (1 : ℤ) • (1 : ℂ); 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = _ at h1
  simp at h1

/-- The companion matrix `[[s, -1], [1, 0]]` of trace `s`, for an element `s` of a
commutative ring. -/
def companionSL {S : Type*} [CommRing S] (s : S) : SL(2, S) :=
  ⟨!![s, -1; 1, 0], by simp [det_fin_two]⟩

/-- The representation of the infinite cyclic group that sends the generator to the
companion matrix `[[s, -1], [1, 0]]`. -/
def companionRep {S : Type*} [CommRing S] (s : S) : Multiplicative ℤ →* SL(2, S) :=
  zpowersHom SL(2, S) (companionSL s)

/-- The trace of the generator in the companion representation is `s`. -/
theorem trace_companionRep_ofAdd_one {S : Type*} [CommRing S] (s : S) :
    (companionRep s (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) S).trace = s := by
  rw [companionRep, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  change (!![s, -1; 1, 0] : Matrix (Fin 2) (Fin 2) S).trace = s
  simp [trace_fin_two]

/-- The trace of the generator separates points: representations of the infinite cyclic group
whose generators have distinct traces define distinct points of the character variety. -/
theorem pointOf_companionRep_injective :
    Function.Injective fun s : ℂ => sl2CharacterVariety.mk (companionRep s) := fun s s' h => by
  have h1 := trace_eq_of_pointOf_eq h (Multiplicative.ofAdd 1)
  rwa [trace_companionRep_ofAdd_one, trace_companionRep_ofAdd_one] at h1

/-- Value: the character variety of the infinite cyclic group is infinite. -/
theorem infinite_sl2CharacterVariety_int : Infinite (sl2CharacterVariety (Multiplicative ℤ)) :=
  Infinite.of_injective _ pointOf_companionRep_injective

/-- Non-instance: the invariant functions that vanish at the generic companion matrix
`[[X, -1], [1, 0]]` over `ℂ[X]` form a prime ideal of the character ring of the infinite cyclic
group, the generic point of the line of traces. It is not a point of the character variety,
whose points are closed points: the trace of the generator does not vanish there and has no
inverse. -/
theorem isPrime_ker_lift_companionRep_X_and_asIdeal_ne :
    (RingHom.ker ((SLRepRing.lift (companionRep (Polynomial.X : Polynomial ℂ))).comp
      (characterRing ℂ 2 (Multiplicative ℤ)).val)).IsPrime ∧
    ∀ x : sl2CharacterVariety (Multiplicative ℤ), x.asIdeal ≠
      RingHom.ker ((SLRepRing.lift (companionRep (Polynomial.X : Polynomial ℂ))).comp
        (characterRing ℂ 2 (Multiplicative ℤ)).val) := by
  refine ⟨RingHom.ker_isPrime _, fun x hx => ?_⟩
  set φ := (SLRepRing.lift (companionRep (Polynomial.X : Polynomial ℂ))).comp
    (characterRing ℂ 2 (Multiplicative ℤ)).val with hφ
  have hτ : φ (characterTrace ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1)) = Polynomial.X := by
    rw [hφ, AlgHom.comp_apply, Subalgebra.coe_val, SLRepRing.lift_characterTrace,
      trace_companionRep_ofAdd_one]
  have hnot : characterTrace ℂ 2 (Multiplicative ℤ) (Multiplicative.ofAdd 1) ∉ x.asIdeal := by
    rw [hx, RingHom.mem_ker, hτ]
    exact Polynomial.X_ne_zero
  obtain ⟨y, i, hi, hyi⟩ := x.isMaximal.exists_inv hnot
  rw [hx, RingHom.mem_ker] at hi
  have h1 := congrArg φ hyi
  rw [map_add, map_mul, hi, add_zero, hτ, map_one] at h1
  exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one (φ y) ((mul_comm _ _).trans h1))

end Unipotent

section ReducedPoints

variable (π : Type*) [Group π]

/-- The points of the character variety are the closed points of the spectrum of its coordinate
ring `ℂ[X] = ℂ[𝒳]/√0`: taking preimages under the quotient map is a bijection from the maximal
ideals of the reduced character ring onto the points of the character variety. -/
theorem exists_equiv_maximalSpectrum_reducedCharacterRing :
    ∃ e : MaximalSpectrum (ReducedCharacterRing ℂ 2 π) ≃ sl2CharacterVariety π,
      ∀ y, (e y).asIdeal =
        y.asIdeal.comap (Ideal.Quotient.mk (nilradical (characterRing ℂ 2 π))) := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk (nilradical (characterRing ℂ 2 π))) :=
    Ideal.Quotient.mk_surjective
  have hle : ∀ x : sl2CharacterVariety π,
      RingHom.ker (Ideal.Quotient.mk (nilradical (characterRing ℂ 2 π))) ≤ x.asIdeal := fun x => by
    rw [Ideal.mk_ker]
    exact nilradical_le_prime x.asIdeal
  refine ⟨⟨fun y => ⟨y.asIdeal.comap _, Ideal.comap_isMaximal_of_surjective _ hsurj⟩,
    fun x => ⟨x.asIdeal.map (Ideal.Quotient.mk (nilradical (characterRing ℂ 2 π))),
      (Ideal.map_eq_top_or_isMaximal_of_surjective _ hsurj x.isMaximal).resolve_left fun h => ?_⟩,
    fun y => MaximalSpectrum.ext (Ideal.map_comap_of_surjective _ hsurj _),
    fun x => MaximalSpectrum.ext ?_⟩, fun y => rfl⟩
  · have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk (nilradical (characterRing ℂ 2 π)))) h
    rw [Ideal.comap_map_of_surjective _ hsurj, Ideal.comap_top, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.2 (hle x)] at h1
    exact x.isMaximal.ne_top h1
  · change Ideal.comap _ (Ideal.map _ x.asIdeal) = x.asIdeal
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 (hle x)]

end ReducedPoints

section Space

/-- A simply connected space has only the trivial character: its fundamental group is trivial,
so every point of its character variety is the point `[1]` of the trivial representation. -/
theorem sl2CharacterVarietyOfSpace_eq_mk_one (S : Type*) [TopologicalSpace S]
    [SimplyConnectedSpace S] (x : sl2CharacterVarietyOfSpace S) :
    x = sl2CharacterVariety.mk 1 :=
  (CharacterVarietyWidening.sl2CharacterVariety_subsingleton _).elim _ _

/-- Value: the character variety of the plane `ℝ²` is a single point, while that of the circle
has more than one (`sl2CharacterVarietyOfSpace_addCircle_nontrivial`). -/
theorem sl2CharacterVarietyOfSpace_plane_subsingleton :
    Subsingleton (sl2CharacterVarietyOfSpace (ℝ × ℝ)) :=
  ⟨fun x y => (sl2CharacterVarietyOfSpace_eq_mk_one (ℝ × ℝ) x).trans
    (sl2CharacterVarietyOfSpace_eq_mk_one (ℝ × ℝ) y).symm⟩

/-- A representation of the fundamental group and its conjugates are one point of the character
variety of the space: its points are characters, not representations. -/
theorem sl2CharacterVarietyOfSpace_mk_conjRep (S : Type) [TopologicalSpace S] [PathConnectedSpace S]
    (ρ : PathConnectedSpace.FundamentalGroup S →* SL(2, ℂ)) (A : GL (Fin 2) ℂ) :
    (sl2CharacterVariety.mk (conjRep A ρ) : sl2CharacterVarietyOfSpace S) =
      sl2CharacterVariety.mk ρ :=
  pointOf_conjRep ρ A

end Space

section GroupIso

variable {π π' : Type*} [Group π] [Group π']

/-- The map of coordinate rings `Rep(π) → Rep(π')` induced by a homomorphism of groups
`φ : π → π'`; it sends the entries of `j(g)` to the entries of `j(φ g)`. -/
def repRingMap (φ : π →* π') : SLRepRing ℂ 2 π →ₐ[ℂ] SLRepRing ℂ 2 π' :=
  SLRepRing.lift ((universalRep ℂ 2 π').comp φ)

/-- Evaluation at a representation `ρ` of `π'`, after the map induced by `φ`, is evaluation at
`ρ ∘ φ`. -/
theorem lift_comp_repRingMap {S : Type*} [CommRing S] [Algebra ℂ S] (φ : π →* π')
    (ρ : π' →* SL(2, S)) :
    (SLRepRing.lift ρ).comp (repRingMap φ) = SLRepRing.lift (ρ.comp φ) :=
  SLRepRing.algHom_ext fun g i j => by
    rw [AlgHom.comp_apply, repRingMap, SLRepRing.lift_universalRep, SLRepRing.lift_universalRep,
      MonoidHom.comp_apply, SLRepRing.lift_universalRep]
    rfl

/-- The map induced by `φ` commutes with the action of `GL_2(ℂ)` by conjugation. -/
theorem conjAction_repRingMap (φ : π →* π') (A : GL (Fin 2) ℂ) (x : SLRepRing ℂ 2 π) :
    conjAction ℂ 2 π' A (repRingMap φ x) = repRingMap φ (conjAction ℂ 2 π A x) := by
  have h1 : conjAction ℂ 2 π' A (repRingMap φ x) =
      SLRepRing.lift ((conjRep A (universalRep ℂ 2 π')).comp φ) x :=
    DFunLike.congr_fun (lift_comp_repRingMap φ (conjRep A (universalRep ℂ 2 π'))) x
  rw [h1, repRingMap, SLRepRing.lift_conjAction]
  rfl

/-- The map induced by `φ` carries invariant functions to invariant functions. -/
theorem repRingMap_mem_characterRing (φ : π →* π') {x : SLRepRing ℂ 2 π}
    (hx : x ∈ characterRing ℂ 2 π) : repRingMap φ x ∈ characterRing ℂ 2 π' :=
  Algebra.mem_iInf.2 fun A => (AlgHom.mem_equalizer _ _ _).2 <| by
    rw [conjAction_repRingMap, (AlgHom.mem_equalizer _ _ _).1 (Algebra.mem_iInf.1 hx A),
      AlgHom.id_apply, AlgHom.id_apply]

/-- The maps induced by an isomorphism of groups and by its inverse are inverse to each
other. -/
theorem repRingMap_symm_repRingMap (φ : π ≃* π') (x : SLRepRing ℂ 2 π) :
    repRingMap φ.symm.toMonoidHom (repRingMap φ.toMonoidHom x) = x := by
  have h := DFunLike.congr_fun
    (lift_comp_repRingMap φ.toMonoidHom ((universalRep ℂ 2 π).comp φ.symm.toMonoidHom)) x
  rw [AlgHom.comp_apply] at h
  change SLRepRing.lift ((universalRep ℂ 2 π).comp φ.symm.toMonoidHom)
    (repRingMap φ.toMonoidHom x) = x
  rw [h]
  have h2 : ((universalRep ℂ 2 π).comp φ.symm.toMonoidHom).comp φ.toMonoidHom =
      universalRep ℂ 2 π := MonoidHom.ext fun g => by simp
  rw [h2, SLRepRing.lift_universalRep_self, AlgHom.id_apply]

/-- Property. The character variety depends only on the isomorphism class of the group: an
isomorphism of groups `φ : π ≃ π'` gives a bijection `X(π') ≃ X(π)` which sends the point of a
representation `ρ` of `π'` to the point of the representation `ρ ∘ φ` of `π`. -/
theorem exists_equiv_sl2CharacterVariety (φ : π ≃* π') :
    ∃ e : sl2CharacterVariety π' ≃ sl2CharacterVariety π,
      ∀ ρ : π' →* SL(2, ℂ),
        e (sl2CharacterVariety.mk ρ) = sl2CharacterVariety.mk (ρ.comp φ.toMonoidHom) := by
  let F : characterRing ℂ 2 π →ₐ[ℂ] characterRing ℂ 2 π' :=
    ((repRingMap φ.toMonoidHom).comp (characterRing ℂ 2 π).val).codRestrict _
      fun x => repRingMap_mem_characterRing φ.toMonoidHom x.2
  let G : characterRing ℂ 2 π' →ₐ[ℂ] characterRing ℂ 2 π :=
    ((repRingMap φ.symm.toMonoidHom).comp (characterRing ℂ 2 π').val).codRestrict _
      fun x => repRingMap_mem_characterRing φ.symm.toMonoidHom x.2
  have hGF : ∀ x, G (F x) = x := fun x => Subtype.ext (repRingMap_symm_repRingMap φ x.1)
  have hFG : ∀ x, F (G x) = x := fun x => Subtype.ext (repRingMap_symm_repRingMap φ.symm x.1)
  let E : characterRing ℂ 2 π ≃ₐ[ℂ] characterRing ℂ 2 π' :=
    AlgEquiv.ofAlgHom F G (AlgHom.ext hFG) (AlgHom.ext hGF)
  refine ⟨⟨fun m => ⟨m.asIdeal.comap E, Ideal.comap_isMaximal_of_equiv E⟩,
    fun m => ⟨m.asIdeal.comap E.symm, Ideal.comap_isMaximal_of_equiv E.symm⟩, fun m => ?_,
    fun m => ?_⟩, fun ρ => ?_⟩
  · refine MaximalSpectrum.ext (Ideal.ext fun x => ?_)
    simp [Ideal.mem_comap]
  · refine MaximalSpectrum.ext (Ideal.ext fun x => ?_)
    simp [Ideal.mem_comap]
  · refine MaximalSpectrum.ext (Ideal.ext fun x => ?_)
    change E x ∈ (sl2CharacterVariety.mk ρ).asIdeal ↔ _
    simp only [sl2CharacterVariety.mk, RingHom.mem_ker, AlgHom.comp_apply, Subalgebra.coe_val]
    have h := DFunLike.congr_fun (lift_comp_repRingMap φ.toMonoidHom ρ) x.1
    rw [AlgHom.comp_apply] at h
    change SLRepRing.lift ρ (repRingMap φ.toMonoidHom x.1) = 0 ↔ _
    rw [h]

end GroupIso

section BasePoint

/-- Property. Independence of the base point: for every point `x` of a path-connected space `S`
the character variety of the fundamental group of `S` at `x` is in bijection with the character
variety of `S`, which is formed at a chosen base point; the bijection sends the point of a
representation `ρ` of `π₁(S, x)` to the point of `ρ ∘ β`, where `β` is the change of base point
along a path to `x`. -/
theorem exists_equiv_sl2CharacterVarietyOfSpace (S : Type*) [TopologicalSpace S]
    [PathConnectedSpace S] (x : S) :
    ∃ e : sl2CharacterVariety (FundamentalGroup.Concat S x) ≃ sl2CharacterVarietyOfSpace S,
      ∀ ρ : FundamentalGroup.Concat S x →* SL(2, ℂ),
        e (sl2CharacterVariety.mk ρ) = sl2CharacterVariety.mk
          (ρ.comp (PathConnectedSpace.fundamentalGroupMulEquiv S x).toMonoidHom) :=
  exists_equiv_sl2CharacterVariety (PathConnectedSpace.fundamentalGroupMulEquiv S x)

end BasePoint

end Skein
