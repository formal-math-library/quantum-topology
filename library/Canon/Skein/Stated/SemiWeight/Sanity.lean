import Canon.Skein.Stated.SemiWeight
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open scoped MatrixGroups DualNumber

namespace SkeinSemiWeightSanity

open Skein

/-- An element of a commutative ring as an element of its centre. -/
def centerMk {R : Type*} [CommRing R] (a : R) : Subring.center R :=
  ⟨a, Subring.mem_center_iff.2 fun g => mul_comm g a⟩

/-- The maximal ideal `ker(f|_Z)` of the centre of a commutative ring, `f` onto `ℚ`. -/
def centerPoint {R : Type*} [CommRing R] (f : R →+* ℚ) (hf : Function.Surjective f) :
    MaximalSpectrum (Subring.center R) :=
  ⟨RingHom.ker (f.comp (Subring.center R).subtype),
    RingHom.ker_isMaximal_of_surjective _ fun q => by
      obtain ⟨a, rfl⟩ := hf q; exact ⟨centerMk a, rfl⟩⟩

/-- The regular representation of the dual numbers `ℚ[ε]`. -/
abbrev dualReg : ℚ[ε] →ₐ[ℚ] Module.End ℚ ℚ[ε] := Algebra.lmul ℚ ℚ[ε]

/-- The point `(ε) = ker(fst)` of `MaxSpec Z(ℚ[ε])`. -/
def dualPoint : MaximalSpectrum (Subring.center ℚ[ε]) :=
  centerPoint (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom fun q => ⟨TrivSqZeroExt.inl q, rfl⟩

/-- `ℚ × ℚ` acting on `ℚ` through the first factor. -/
abbrev fstRep : ℚ × ℚ →ₐ[ℚ] Module.End ℚ ℚ := (Algebra.lmul ℚ ℚ).comp (AlgHom.fst ℚ ℚ ℚ)

/-- The point `ker(snd)` of `MaxSpec Z(ℚ × ℚ)`. -/
def sndPoint : MaximalSpectrum (Subring.center (ℚ × ℚ)) :=
  centerPoint (RingHom.snd ℚ ℚ) fun q => ⟨(0, q), rfl⟩

/-- The unipotent `u = [[1, 1], [0, 1]] ∈ SL₂(ℚ)`. -/
def unip : SL(2, ℚ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The unipotent `-u = [[-1, -1], [0, -1]] ∈ SL₂(ℚ)`. -/
def negUnip : SL(2, ℚ) := ⟨!![-1, -1; 0, -1], by simp [Matrix.det_fin_two_of]⟩

/-- The hyperbolic `d = diag(2, 1/2) ∈ SL₂(ℚ)`. -/
def hyp : SL(2, ℚ) := ⟨!![2, 0; 0, 1 / 2], by norm_num [Matrix.det_fin_two_of]⟩

theorem ne_of_entry {g g' : SL(2, ℚ)} (i j : Fin 2)
    (h : (g : Matrix (Fin 2) (Fin 2) ℚ) i j ≠ (g' : Matrix (Fin 2) (Fin 2) ℚ) i j) : g ≠ g' :=
  fun e => h (by rw [e])

theorem one_ne_negOne : (1 : SL(2, ℚ)) ≠ -1 := ne_of_entry 0 0 (by norm_num)
theorem unip_ne_one : unip ≠ 1 := ne_of_entry 0 1 (by simp [unip])
theorem unip_ne_negOne : unip ≠ -1 := ne_of_entry 0 1 (by simp [unip])
theorem negUnip_ne_one : negUnip ≠ 1 := ne_of_entry 0 1 (by simp [negUnip])
theorem negUnip_ne_negOne : negUnip ≠ -1 := ne_of_entry 0 1 (by norm_num [negUnip])
theorem hyp_ne_one : hyp ≠ 1 := ne_of_entry 0 0 (by norm_num [hyp])
theorem hyp_ne_negOne : hyp ≠ -1 := ne_of_entry 0 0 (by norm_num [hyp])

theorem trace_one : Matrix.trace ((1 : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  norm_num [Matrix.trace_fin_two]
theorem trace_negOne : Matrix.trace ((-1 : SL(2, ℚ)) : Matrix (Fin 2) (Fin 2) ℚ) = -2 := by
  norm_num [Matrix.trace_fin_two]
theorem trace_unip : Matrix.trace (unip : Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  norm_num [Matrix.trace_fin_two, unip]
theorem trace_negUnip : Matrix.trace (negUnip : Matrix (Fin 2) (Fin 2) ℚ) = -2 := by
  norm_num [Matrix.trace_fin_two, negUnip]
theorem trace_hyp : Matrix.trace (hyp : Matrix (Fin 2) (Fin 2) ℚ) = 5 / 2 := by
  norm_num [Matrix.trace_fin_two, hyp]

/-- The zero representation has full shadow the unit ideal of `Z`.
Catalogue: qt-def-full-shadow-of-an-indecomposable-semi-weight-representation. -/
theorem fullShadow_eq_top_of_subsingleton {k R V : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Subsingleton V] (r : R →ₐ[k] Module.End k V) :
    fullShadow r = ⊤ := by
  rw [Ideal.eq_top_iff_one, fullShadow, Ideal.mem_comap, RingHom.mem_ker]
  exact LinearMap.ext fun v => Subsingleton.elim _ _

/-- The regular representation of `ℚ[ε]` has full shadow `0`; it is not radical-closed to `(ε)`
(`ε² = 0` but `ε ∉ I_r`).
Catalogue: qt-def-full-shadow-of-an-indecomposable-semi-weight-representation. -/
theorem fullShadow_dualReg :
    fullShadow dualReg = ⊥ ∧ centerMk (ε : ℚ[ε]) ∉ fullShadow dualReg := by
  have h : fullShadow dualReg = ⊥ := by
    ext z
    rw [fullShadow, Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    refine ⟨fun hz => Subtype.ext (Algebra.lmul_injective (R := ℚ) (hz.trans (map_zero _).symm)),
      fun hz => by subst hz; exact map_zero _⟩
  refine ⟨h, fun he => ?_⟩
  rw [h, Ideal.mem_bot] at he
  have := congrArg (fun z : Subring.center ℚ[ε] => TrivSqZeroExt.snd (z : ℚ[ε])) he
  simp [centerMk] at this

/-- For `ℚ × ℚ` acting on `ℚ` through the first factor, `(0, 1) ∈ I_r` and `(1, 0) ∉ I_r`.
Catalogue: qt-def-full-shadow-of-an-indecomposable-semi-weight-representation. -/
theorem fullShadow_fstRep : centerMk ((0, 1) : ℚ × ℚ) ∈ fullShadow fstRep ∧
    centerMk ((1, 0) : ℚ × ℚ) ∉ fullShadow fstRep := by
  simp only [fullShadow, Ideal.mem_comap, RingHom.mem_ker]
  refine ⟨LinearMap.ext fun v => by simp [centerMk], fun h => ?_⟩
  have := LinearMap.congr_fun h 1
  simp [centerMk] at this

/-- The zero representation has no maximal shadow.
Catalogue: qt-def-maximal-shadow-of-an-indecomposable-semi-weight-representati. -/
theorem not_isMaximalShadow_of_subsingleton {k R V : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Subsingleton V] (r : R →ₐ[k] Module.End k V)
    (x : MaximalSpectrum (Subring.center R)) : ¬IsMaximalShadow r x := by
  intro h
  rw [IsMaximalShadow, fullShadow_eq_top_of_subsingleton, top_le_iff] at h
  exact x.isMaximal.ne_top h

/-- The maximal shadow of the regular representation of `ℚ[ε]` is `(ε)`, although its full
shadow is `0`.
Catalogue: qt-def-maximal-shadow-of-an-indecomposable-semi-weight-representati. -/
theorem isMaximalShadow_dualReg : IsMaximalShadow dualReg dualPoint := by
  rw [IsMaximalShadow, fullShadow_dualReg.1]
  exact bot_le

/-- `ker(snd)` is not a maximal shadow of `ℚ × ℚ` acting through the first factor.
Catalogue: qt-def-maximal-shadow-of-an-indecomposable-semi-weight-representati. -/
theorem not_isMaximalShadow_fstRep_snd : ¬IsMaximalShadow fstRep sndPoint := fun h => by
  have := h fullShadow_fstRep.1
  simp [sndPoint, centerPoint, centerMk] at this

/-- The zero representation has middle shadow the unit ideal, for every `Z¹`.
Catalogue: qt-def-middle-shadow-of-an-indecomposable-semi-weight-representatio. -/
theorem middleShadow_eq_top_of_subsingleton {k R V : Type*} [CommRing k] [Ring R]
    [Algebra k R] [AddCommGroup V] [Module k V] [Subsingleton V]
    (Z₁ : Subring (Subring.center R)) (r : R →ₐ[k] Module.End k V) : middleShadow Z₁ r = ⊤ := by
  rw [middleShadow, fullShadow_eq_top_of_subsingleton, Ideal.comap_top]

/-- With `Z¹ = Z`, the middle shadow of the regular representation of `ℚ[ε]` is `0`.
Catalogue: qt-def-middle-shadow-of-an-indecomposable-semi-weight-representatio. -/
theorem middleShadow_top_dualReg (z : (⊤ : Subring (Subring.center ℚ[ε]))) :
    z ∈ middleShadow ⊤ dualReg ↔ z = 0 := by
  rw [middleShadow, fullShadow_dualReg.1, Ideal.mem_comap, Ideal.mem_bot]
  exact ⟨fun h => Subtype.ext h, fun h => by subst h; exact map_zero _⟩

/-- Every representation factors through `R_{x̃}` at its middle shadow `x̃`.
Catalogue: qt-def-middle-shadow-of-an-indecomposable-semi-weight-representatio. -/
theorem exists_lift_middleQuotient {k R V : Type*} [CommRing k] [Ring R] [Algebra k R]
    [AddCommGroup V] [Module k V] (Z₁ : Subring (Subring.center R))
    (r : R →ₐ[k] Module.End k V) :
    ∃ f : MiddleQuotient Z₁ (middleShadow Z₁ r) →ₐ[k] Module.End k V,
      f.comp (RingQuot.mkAlgHom k _) = r :=
  ⟨RingQuot.liftAlgHom k ⟨r, fun a b ⟨⟨z, hz, ha⟩, hb⟩ => by
      rw [ha, hb, map_zero]
      exact hz⟩,
    AlgHom.ext fun a => by simp⟩

/-- `R_{x̃}` at the unit ideal of `Z¹` is the zero ring.
Catalogue: qt-def-middle-shadow-of-an-indecomposable-semi-weight-representatio. -/
theorem subsingleton_middleQuotient_top {R : Type*} [Ring R] (Z₁ : Subring (Subring.center R)) :
    Subsingleton (MiddleQuotient Z₁ ⊤) := by
  have := RingQuot.mkRingHom_rel
    (r := fun a b : R => (∃ z ∈ (⊤ : Ideal Z₁), a = ((z : Subring.center R) : R)) ∧ b = 0)
    (x := 1) (y := 0) ⟨⟨1, Submodule.mem_top, rfl⟩, rfl⟩
  rw [map_one, map_zero] at this
  exact subsingleton_of_zero_eq_one this.symm

/-- Central monodromy on `X̂` (`N = 3`): `(1, -2)` and `(-1, 2)` are of type 0 (regular points),
`(1, 1)` and `(-1, -1)` of type 2 (singular points).
Catalogue: qt-def-partition-of-inner-punctures-by-the-local-type-of-a-full-sha. -/
theorem punctureLocalType_central :
    punctureLocalType (1 : SL(2, ℚ)) (-2) = 0 ∧ punctureLocalType (1 : SL(2, ℚ)) 1 = 2 ∧
      punctureLocalType (-1 : SL(2, ℚ)) (-1) = 2 ∧ punctureLocalType (-1 : SL(2, ℚ)) 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold punctureLocalType <;> split_ifs <;>
    first
      | rfl
      | (exfalso; norm_num [one_ne_negOne, one_ne_negOne.symm, trace_one, trace_negOne] at *)

/-- Parabolic monodromy on `X̂` (`N = 3`): `(u, 1)` and `(-u, -1)` are of type 1, `(u, -2)` of
type 0.
Catalogue: qt-def-partition-of-inner-punctures-by-the-local-type-of-a-full-sha. -/
theorem punctureLocalType_unipotent :
    punctureLocalType unip 1 = 1 ∧ punctureLocalType negUnip (-1) = 1 ∧
      punctureLocalType unip (-2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold punctureLocalType <;> split_ifs <;>
    first
      | rfl
      | (exfalso; norm_num [unip_ne_one, unip_ne_negOne, negUnip_ne_one, negUnip_ne_negOne,
          trace_unip, trace_negUnip] at *)

/-- Hyperbolic monodromy (`tr d = 5/2 ≠ ±2`) is of type 0 whatever `h`.
Catalogue: qt-def-partition-of-inner-punctures-by-the-local-type-of-a-full-sha. -/
theorem punctureLocalType_hyp (h : ℚ) : punctureLocalType hyp h = 0 := by
  unfold punctureLocalType
  split_ifs <;>
    first
      | rfl
      | (exfalso; norm_num [hyp_ne_one, hyp_ne_negOne, trace_hyp] at *)

/-- With no inner puncture there is exactly one coloring, the empty map.
Catalogue: qt-def-coloring-compatible-with-a-full-shadow. -/
theorem compatibleColorings_of_isEmpty (g : Empty → SL(2, ℚ)) (h : Empty → ℚ) :
    ∃! σ, σ ∈ compatibleColorings g h :=
  ⟨fun p => p.elim, fun p => p.elim, fun _ _ => funext fun p => p.elim⟩

/-- At a regular puncture of type 0 the only colour is `S`: not `S̄`, not `P`.
Catalogue: qt-def-coloring-compatible-with-a-full-shadow. -/
theorem compatibleColorings_regular :
    (fun _ => (.S, 0)) ∈ compatibleColorings (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => -2) ∧
      (fun _ => (.S, 1)) ∉ compatibleColorings (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => -2) ∧
      (fun _ => (.P, 0)) ∉ compatibleColorings (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => -2) := by
  have h0 : punctureLocalType (1 : SL(2, ℚ)) (-2) = 0 := punctureLocalType_central.1
  refine ⟨fun p => ⟨fun _ => rfl, fun h1 => ?_⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h1 : punctureLocalType (1 : SL(2, ℚ)) (-2) = 1).symm.trans h0) (by decide)
  · have := (h ()).1 h0; simp at this
  · have := (h ()).1 h0; simp at this

/-- At a type-1 puncture `P` is a colour and `P̄`, `S̄` are not.
Catalogue: qt-def-coloring-compatible-with-a-full-shadow. -/
theorem compatibleColorings_parabolic :
    (fun _ => (.P, 0)) ∈ compatibleColorings (fun _ : Unit => unip) (fun _ => 1) ∧
      (fun _ => (.P, 1)) ∉ compatibleColorings (fun _ : Unit => unip) (fun _ => 1) ∧
      (fun _ => (.S, 1)) ∉ compatibleColorings (fun _ : Unit => unip) (fun _ => 1) := by
  have h1 : punctureLocalType unip 1 = 1 := punctureLocalType_unipotent.1
  refine ⟨fun p => ⟨fun h0 => ?_, fun _ => Or.inr rfl⟩, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h0 : punctureLocalType unip 1 = 0).symm.trans h1) (by decide)
  · have := (h ()).2 h1; simp at this
  · have := (h ()).2 h1; simp at this

/-- At a type-2 puncture every colour is allowed, e.g. `Ω̄¹ = ((2, 1), 1)`.
Catalogue: qt-def-coloring-compatible-with-a-full-shadow. -/
theorem compatibleColorings_singular :
    (fun _ => (.omega 1, 1)) ∈
      compatibleColorings (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => 1) := by
  have h2 : punctureLocalType (1 : SL(2, ℚ)) 1 = 2 := punctureLocalType_central.2.1
  refine fun p => ⟨fun h0 => ?_, fun h1 => ?_⟩
  · exact absurd ((h0 : punctureLocalType (1 : SL(2, ℚ)) 1 = 0).symm.trans h2) (by decide)
  · exact absurd ((h1 : punctureLocalType (1 : SL(2, ℚ)) 1 = 1).symm.trans h2) (by decide)

/-- Punctures of types `(2, 2, 1)`: `m(x̂) = |P̊₂| = 2`.
Catalogue: qt-def-coloring-compatible-with-a-full-shadow. -/
theorem singularPunctureCount_example :
    singularPunctureCount ![(1 : SL(2, ℚ)), -1, unip] ![(1 : ℚ), -1, 1] = 2 := by
  obtain ⟨-, h1, h2, -⟩ := punctureLocalType_central
  have h3 := punctureLocalType_unipotent.1
  have : innerPuncturePart ![(1 : SL(2, ℚ)), -1, unip] ![(1 : ℚ), -1, 1] 2 = {0, 1} := by
    ext p
    fin_cases p <;> simp [innerPuncturePart, h1, h2, h3]
  rw [singularPunctureCount, this, Set.ncard_pair (by decide)]

/-- A single regular puncture `(1, -2)`: `P̊₀ = P̊` and `m(x̂) = 0`.
Catalogue: qt-def-coloring-compatible-with-a-full-shadow. -/
theorem singularPunctureCount_regular :
    innerPuncturePart (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => (-2 : ℚ)) 0 = Set.univ ∧
      singularPunctureCount (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => (-2 : ℚ)) = 0 := by
  have h0 : punctureLocalType (1 : SL(2, ℚ)) (-2) = 0 := punctureLocalType_central.1
  have h2 : innerPuncturePart (fun _ : Unit => (1 : SL(2, ℚ))) (fun _ => (-2 : ℚ)) 2 = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hp =>
      absurd ((hp : punctureLocalType (1 : SL(2, ℚ)) (-2) = 2).symm.trans h0) (by decide)
  exact ⟨Set.eq_univ_of_forall fun _ => h0, by rw [singularPunctureCount, h2, Set.ncard_empty]⟩

end SkeinSemiWeightSanity
