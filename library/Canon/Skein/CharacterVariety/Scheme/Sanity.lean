import Canon.Skein.CharacterVariety.Scheme
import Canon.Skein.CharacterVariety.Trace.Sanity
import Mathlib.RepresentationTheory.Irreducible

open scoped Manifold

open AlgebraicGeometry TensorProduct Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein

section Helpers

variable {G : Type*} [Group G]

/-- Applying `h_φ` to a matrix entry of the universal representation gives the matching entry
of `φ`. -/
theorem lift_universalRep_apply (φ : G →* SL(2, ℂ)) (s : G) (k l : Fin 2) :
    SLRepRing.lift φ
        ((universalRep ℂ 2 G s : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)) k l) =
      (φ s : Matrix (Fin 2) (Fin 2) ℂ) k l := by
  have key := MvPolynomial.aeval_X (R := ℂ)
    (fun q : G × Fin 2 × Fin 2 => (φ q.1 : Matrix (Fin 2) (Fin 2) ℂ) q.2.1 q.2.2) (s, k, l)
  exact key

/-- The homomorphism `h_φ` takes the universal trace `Tr j(s)` to `tr φ(s)`. -/
theorem lift_characterTrace (φ : G →* SL(2, ℂ)) (s : G) :
    SLRepRing.lift φ ((characterTrace ℂ 2 G s : characterRing ℂ 2 G) : SLRepRing ℂ 2 G) =
      (φ s : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  change SLRepRing.lift φ (Matrix.trace
    (universalRep ℂ 2 G s : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G))) = _
  simp only [Matrix.trace, map_sum]
  exact Finset.sum_congr rfl (fun k _ => lift_universalRep_apply φ s k k)

/-- The maximal ideal of the point `[φ]` contains `Tr j(s) - tr φ(s)`. -/
theorem characterTrace_sub_mem_mk (φ : G →* SL(2, ℂ)) (s : G) :
    characterTrace ℂ 2 G s - algebraMap ℂ _ (φ s : Matrix (Fin 2) (Fin 2) ℂ).trace ∈
      (sl2CharacterVariety.mk φ).asIdeal := by
  have hev : ((SLRepRing.lift φ).comp (characterRing ℂ 2 G).val) (characterTrace ℂ 2 G s) =
      (φ s : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [AlgHom.comp_apply, Subalgebra.coe_val, lift_characterTrace]
  change _ ∈ RingHom.ker ((SLRepRing.lift φ).comp (characterRing ℂ 2 G).val)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hev, AlgHom.commutes, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- If `Tr j(s) - z` lies in the maximal ideal `p`, then `z` is the value `t_s(p)`; so this
scalar is unique. -/
theorem trace_eq_of_sub_mem {s : G} {p : sl2CharacterVariety G} {z : ℂ}
    (hz : characterTrace ℂ 2 G s - algebraMap ℂ _ z ∈ p.asIdeal) :
    sl2CharacterVariety.trace s p = z := by
  have hw : ∃ w : ℂ, characterTrace ℂ 2 G s - algebraMap ℂ _ w ∈ p.asIdeal := ⟨z, hz⟩
  rw [sl2CharacterVariety.trace, dif_pos hw]
  by_contra hwz
  have hsub := p.asIdeal.sub_mem hw.choose_spec hz
  rw [sub_sub_sub_cancel_left, ← map_sub] at hsub
  -- A nonzero scalar is a unit, so it cannot lie in a proper ideal.
  refine p.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ hsub ?_)
  exact (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (Ne.symm hwz))).map
    (algebraMap ℂ (characterRing ℂ 2 G))

/-- The universal trace is conjugation invariant: `Tr j(s t s⁻¹) = Tr j(t)`. -/
theorem characterTrace_conj (s t : G) :
    characterTrace ℂ 2 G (s * t * s⁻¹) = characterTrace ℂ 2 G t := by
  refine Subtype.ext ?_
  change Matrix.trace
      (universalRep ℂ 2 G (s * t * s⁻¹) : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)) =
    Matrix.trace (universalRep ℂ 2 G t : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G))
  rw [mul_assoc, map_mul, map_mul, map_inv, SpecialLinearGroup.coe_mul, trace_mul_comm,
    ← SpecialLinearGroup.coe_mul, inv_mul_cancel_right]

/-- Trace functions are conjugation invariant: `t_{s t s⁻¹} = t_t`. -/
theorem trace_conj (s t : G) (p : sl2CharacterVariety G) :
    sl2CharacterVariety.trace (s * t * s⁻¹) p = sl2CharacterVariety.trace t p := by
  unfold sl2CharacterVariety.trace
  rw [characterTrace_conj]

end Helpers

/-- The diagonal matrix with entries `2` and `1/2`, as an element of `SL₂(ℂ)`. -/
def diagTwo : SL(2, ℂ) :=
  ⟨!![2, 0; 0, 1 / 2],
    by norm_num [det_fin_two_of]⟩

/-- The unipotent matrix `!![1, 1; 0, 1]`, upper triangular. -/
def upperUnip : SL(2, ℂ) :=
  ⟨!![1, 1; 0, 1],
    by norm_num [det_fin_two_of]⟩

/-- The unipotent matrix `!![1, 0; 1, 1]`, lower triangular. -/
def lowerUnip : SL(2, ℂ) :=
  ⟨!![1, 0; 1, 1],
    by norm_num [det_fin_two_of]⟩

/-- The representation of `ℤ` in `SL₂(ℂ)` that takes `1` to `diag(2, 1/2)`. -/
def diagRep : Multiplicative ℤ →* SL(2, ℂ) :=
  zpowersHom _ diagTwo

/-- The representation of the free group `F₂ = ⟨a, b⟩` in `SL₂(ℂ)` with
`a ↦ !![1, 1; 0, 1]` and `b ↦ !![1, 0; 1, 1]`. -/
def unipRep : FreeGroup (Fin 2) →* SL(2, ℂ) :=
  FreeGroup.lift ![upperUnip, lowerUnip]

/-- For the free generators `a, b` of `F₂`, the element `[a, b] = a b a⁻¹ b⁻¹`. -/
def freeCommutator : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1 *
  (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

/-- The homomorphism `ω : ℤ → ℂ/ℤ`, `ω(n) = n/4 mod ℤ`, seen as a class in
`H¹(S¹; ℂ/ℤ) = Hom(ℤ, ℂ/ℤ)`. -/
def quarterClass :
    Additive (Multiplicative ℤ) →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ) :=
  zmultiplesHom _
    (QuotientAddGroup.mk (1 / 4 : ℂ))

theorem trace_diagRep :
    Matrix.trace (diagRep (.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) = 5 / 2 := by
  have hone : diagRep (.ofAdd 1) = diagTwo := zpow_one diagTwo
  rw [hone]
  norm_num [trace_fin_two_of, diagTwo]

/-- The trace function of the identity element takes the value `2` everywhere. -/
theorem sl2CharacterVariety.trace_one {G : Type*} [Group G] (p : sl2CharacterVariety G) :
    sl2CharacterVariety.trace 1 p = 2 := by
  have htwo : characterTrace ℂ 2 G 1 = algebraMap ℂ _ 2 := by
    refine Subtype.ext ?_
    change Matrix.trace (universalRep ℂ 2 G 1 : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)) =
      algebraMap ℂ (SLRepRing ℂ 2 G) 2
    rw [map_one, SpecialLinearGroup.coe_one]
    rw [Matrix.trace_one, Fintype.card_fin]
    simp only [Nat.cast_ofNat]
    exact (map_ofNat (algebraMap ℂ (SLRepRing ℂ 2 G)) 2).symm
  refine trace_eq_of_sub_mem ?_
  rw [htwo, sub_self]
  exact p.asIdeal.zero_mem

/-- Agreement: at the point `[φ]`, the function `t_s` takes the value `tr φ(s)`. -/
theorem sl2CharacterVariety.trace_mk {G : Type*} [Group G] (φ : G →* SL(2, ℂ)) (s : G) :
    sl2CharacterVariety.trace s (sl2CharacterVariety.mk φ) =
      (φ s : Matrix (Fin 2) (Fin 2) ℂ).trace :=
  trace_eq_of_sub_mem (characterTrace_sub_mem_mk φ s)

section Loops

variable {Y : Type*} [TopologicalSpace Y] [PathConnectedSpace Y]

/-- Characterisation: when a loop is based at the chosen basepoint, its trace function is that
of its class in the fundamental group. -/
theorem sl2CharacterVariety.loopTrace_basepoint (l : Path
      (PathConnectedSpace.nonempty (X := Y)).some (PathConnectedSpace.nonempty (X := Y)).some)
    (p : sl2CharacterVarietyOfSpace Y) :
    sl2CharacterVariety.loopTrace l p =
      sl2CharacterVariety.trace (FundamentalGroup.Concat.mk l) p := by
  rw [sl2CharacterVariety.loopTrace]
  rw [← FundamentalGroup.Concat.mk_mul_mk, ← FundamentalGroup.Concat.mk_mul_mk,
    ← FundamentalGroup.Concat.inv_mk]
  exact trace_conj _ _ p

/-- Degenerate: a multicurve with no components has `T_∅ = 1`, the empty product. -/
theorem sl2CharacterVariety.multicurveTrace_empty {q : Empty → Y} (l : ∀ e, Path (q e) (q e))
    (p : sl2CharacterVarietyOfSpace Y) : sl2CharacterVariety.multicurveTrace l p = 1 := by
  unfold sl2CharacterVariety.multicurveTrace
  simp

/-- For the multicurve made of one constant loop, `T_h = -tr(I) = -2`. -/
theorem sl2CharacterVariety.multicurveTrace_refl (p : sl2CharacterVarietyOfSpace Y) :
    sl2CharacterVariety.multicurveTrace (fun _ : Unit =>
      Path.refl (PathConnectedSpace.nonempty (X := Y)).some) p = -2 := by
  have hconst : sl2CharacterVariety.loopTrace
      (Path.refl (PathConnectedSpace.nonempty (X := Y)).some) p = 2 := by
    rw [sl2CharacterVariety.loopTrace_basepoint, ← FundamentalGroup.Concat.one_eq_mk_refl,
      sl2CharacterVariety.trace_one]
  rw [sl2CharacterVariety.multicurveTrace, Fintype.prod_unique, hconst]

/-- Two loops with the same value at every time have the same trace function. -/
theorem sl2CharacterVariety.loopTrace_congr {p q : Y} (α : Path p p) (β : Path q q)
    (hαβ : ∀ t, α t = β t) :
    sl2CharacterVariety.loopTrace α = sl2CharacterVariety.loopTrace β := by
  have hpq : p = q := α.source.symm.trans ((hαβ 0).trans β.source)
  subst hpq
  rw [show α = β from Path.ext (funext hαβ)]

/-- The universal trace does not see inversion, `Tr j(s⁻¹) = Tr j(s)`: in `SL₂` the inverse is
the adjugate, and `tr adj A = tr A`. -/
theorem characterTrace_inv {G : Type*} [Group G] (s : G) :
    characterTrace ℂ 2 G s⁻¹ = characterTrace ℂ 2 G s := by
  refine Subtype.ext ?_
  change Matrix.trace (universalRep ℂ 2 G s⁻¹ : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G)) =
    Matrix.trace (universalRep ℂ 2 G s : Matrix (Fin 2) (Fin 2) (SLRepRing ℂ 2 G))
  rw [map_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two_of, trace_fin_two]
  exact add_comm _ _

/-- An element and its inverse have the same trace function: `t_{s⁻¹} = t_s`. -/
theorem sl2CharacterVariety.trace_inv {G : Type*} [Group G] (s : G)
    (p : sl2CharacterVariety G) :
    sl2CharacterVariety.trace s⁻¹ p = sl2CharacterVariety.trace s p := by
  unfold sl2CharacterVariety.trace
  rw [characterTrace_inv]

/-- Reversing a loop leaves its trace function unchanged. -/
theorem sl2CharacterVariety.loopTrace_symm {q : Y} (l : Path q q) :
    sl2CharacterVariety.loopTrace l.symm = sl2CharacterVariety.loopTrace l := by
  refine funext fun p => ?_
  iterate 2 rw [sl2CharacterVariety.loopTrace]
  rw [← sl2CharacterVariety.trace_inv, FundamentalGroup.Concat.inv_mk]
  rw [Path.trans_symm, Path.trans_symm]
  rw [Path.symm_symm, Path.symm_symm]
  -- What is left is a reassociation of the three concatenated paths.
  congr 1
  exact congrArg (fun κ => MulOpposite.op (FundamentalGroup.fromPath κ)) <| Quotient.sound
    ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩

end Loops

/-- Agreement: `φ` satisfies `IsIrreducibleSL2Rep` exactly when its action on `ℂ²` is irreducible
in the sense of Mathlib's `Representation.IsIrreducible`. Indeed, a subrepresentation of `ℂ²` that
is neither zero nor everything is a line, and a vector spanning it is a common eigenvector. -/
theorem isIrreducibleSL2Rep_iff_representation_isIrreducible {G : Type*} [Group G]
    (φ : G →* SL(2, ℂ)) :
    IsIrreducibleSL2Rep φ ↔
      Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        (SpecialLinearGroup.toLin'.comp φ) : Representation ℂ G (Fin 2 → ℂ)) := by
  set θ : Representation ℂ G (Fin 2 → ℂ) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (SpecialLinearGroup.toLin'.comp φ)
  have hθ : ∀ s w, θ s w = (φ s : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w := fun _ _ => rfl
  have hbasis : (Pi.single 0 1 : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  constructor
  · intro hφ
    have : Nontrivial (Subrepresentation θ) := by
      refine ⟨⊥, ⊤, fun heq => hbasis ?_⟩
      have hmem : (Pi.single 0 1 : Fin 2 → ℂ) ∈ (⊥ : Subrepresentation θ).toSubmodule :=
        heq ▸ Submodule.mem_top
      exact (Submodule.mem_bot ℂ).1 hmem
    refine ⟨fun U => ?_⟩
    by_contra hU
    obtain ⟨hU₀, hU₁⟩ := not_or.1 hU
    have hS₀ : U.toSubmodule ≠ ⊥ := fun e => hU₀ (Subrepresentation.toSubmodule_injective e)
    have hS₁ : U.toSubmodule ≠ ⊤ := fun e => hU₁ (Subrepresentation.toSubmodule_injective e)
    obtain ⟨u, huU, hu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS₀
    -- By dimension count, `U` is the line through `u`.
    have hlt := Submodule.finrank_lt hS₁
    rw [Module.finrank_fin_fun] at hlt
    have hspan : Submodule.span ℂ {u} = U.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 huU)
        (by rw [finrank_span_singleton hu]; omega)
    refine hφ ⟨u, hu, fun s => ?_⟩
    have hsu := U.apply_mem_toSubmodule s huU
    rw [← hspan, hθ] at hsu
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hsu
    exact ⟨b, hb.symm⟩
  · rintro hθirr ⟨u, hu, hev⟩
    -- A common eigenvector spans an invariant line.
    let D : Subrepresentation θ :=
      ⟨Submodule.span ℂ {u}, fun s w hwu => by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hwu
        obtain ⟨b, hb⟩ := hev s
        rw [map_smul, hθ, hb, smul_smul]
        exact Submodule.mem_span_singleton.2 ⟨t * b, rfl⟩⟩
    rcases hθirr.eq_bot_or_eq_top D with hD | hD
    · have hzero : u ∈ (⊥ : Subrepresentation θ).toSubmodule :=
        hD ▸ Submodule.mem_span_singleton_self u
      exact hu ((Submodule.mem_bot ℂ).1 hzero)
    · have hone := finrank_span_singleton (K := ℂ) hu
      rw [show Submodule.span ℂ {u} = ⊤ from congrArg Subrepresentation.toSubmodule hD,
        finrank_top, Module.finrank_fin_fun] at hone
      omega

/-- Non-instance: if every `φ(s)` is diagonal then `φ` is reducible, since `e₀` is an eigenvector
of all of them. -/
theorem not_isIrreducibleSL2Rep_of_isDiag {G : Type*} [Group G] (φ : G →* SL(2, ℂ))
    (hdiag : ∀ s, (φ s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) : ¬ IsIrreducibleSL2Rep φ := by
  intro hφ
  refine hφ ⟨Pi.single 0 1, fun hu => by simpa using congrFun hu 0, fun s =>
    ⟨(φ s : Matrix (Fin 2) (Fin 2) ℂ) 0 0, ?_⟩⟩
  have hlow := hdiag s (show (1 : Fin 2) ≠ 0 by decide)
  ext k
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hlow]

/-- Instance: the character of the representation `a ↦ !![1, 1; 0, 1]`, `b ↦ !![1, 0; 1, 1]` of
`F₂` is irreducible. -/
theorem sl2CharacterVariety.isIrreducible_unipRep : sl2CharacterVariety.IsIrreducible
    (sl2CharacterVariety.mk unipRep) := by
  refine ⟨unipRep, ?_, rfl⟩
  rintro ⟨u, hu, hev⟩
  obtain ⟨a, ha⟩ := hev (FreeGroup.of 0)
  obtain ⟨b, hb⟩ := hev (FreeGroup.of 1)
  have ha₀ : u 0 + u 1 = a * u 0 := by
    simpa [unipRep, upperUnip, mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
  have ha₁ : u 1 = a * u 1 := by
    simpa [unipRep, upperUnip, mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
  have hb₁ : u 0 + u 1 = b * u 1 := by
    simpa [unipRep, lowerUnip, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 1
  -- Eliminating `a` from the first two equations leaves `(u 1)² = 0`.
  have hmul : u 1 * u 1 = 0 := by linear_combination u 1 * ha₀ - u 0 * ha₁
  have hu₁ : u 1 = 0 := mul_self_eq_zero.1 hmul
  have hu₀ : u 0 = 0 := by linear_combination hb₁ + (b - 1) * hu₁
  exact hu (funext fun k => by fin_cases k <;> simp [hu₀, hu₁])

/-- Degenerate: the character variety of the trivial group has no irreducible point. -/
theorem sl2CharacterVariety.not_isIrreducible_unit (p : sl2CharacterVariety Unit) :
    ¬ p.IsIrreducible := by
  rintro ⟨φ, hφ, -⟩
  refine hφ ⟨Pi.single 0 1, fun hu => by simpa using congrFun hu 0, fun s => ⟨1, ?_⟩⟩
  have hs : φ s = 1 := by rw [Subsingleton.elim s 1, map_one]
  rw [hs, SpecialLinearGroup.coe_one, one_mulVec, one_smul]
/-- The unipotent representation sends the commutator `[a, b]` to a matrix of trace `3`. -/
theorem trace_unipRep_commutator : Matrix.trace
    (unipRep freeCommutator : Matrix (Fin 2) (Fin 2) ℂ) = 3 := by
  have hupper : ((upperUnip⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, -1; 0, 1] := by
    rw [SpecialLinearGroup.coe_inv]
    simp [upperUnip, adjugate_fin_two_of]
  have hlower : ((lowerUnip⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; -1, 1] := by
    rw [SpecialLinearGroup.coe_inv]
    simp [lowerUnip, adjugate_fin_two_of]
  simp only [freeCommutator, map_mul, map_inv]
  simp only [unipRep, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
    SpecialLinearGroup.coe_mul, hupper, hlower]
  norm_num [trace_fin_two_of, mul_fin_two, lowerUnip, upperUnip]

/-- Non-instance: the unipotent representation has a non-abelian character. Diagonal matrices
commute, so a diagonal representation gives `[a, b]` the trace `2`, whereas here it is `3`. -/
theorem sl2CharacterVariety.not_isAbelian_unipRep : ¬ sl2CharacterVariety.IsAbelian
    (sl2CharacterVariety.mk unipRep) := by
  rintro ⟨φ, hφ, hχ⟩
  have hcomm : Commute (φ (FreeGroup.of 0)) (φ (FreeGroup.of 1)) := by
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      ← (hφ (FreeGroup.of 0)).diagonal_diag, ← (hφ (FreeGroup.of 1)).diagonal_diag]
    iterate 2 rw [diagonal_mul_diagonal]
    simp only [mul_comm]
  have htriv : φ freeCommutator = 1 := by
    simp only [freeCommutator, map_mul, map_inv, hcomm.eq]
    group
  have key := congrArg (sl2CharacterVariety.trace freeCommutator) hχ
  simp only [sl2CharacterVariety.trace_mk, htriv, trace_unipRep_commutator,
    SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin] at key
  norm_num at key

/-- The matrix of `ρ_η(s)` is diagonal with entries `e(η s)` and `e(η s)⁻¹`. -/
theorem abelianRepOfClass_coe {G : Type*} [Group G]
    (η : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) (s : G) :
    (abelianRepOfClass η s : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((expQuotInt (η (.ofMul s))).toMul : ℂ), 0;
        0, (((expQuotInt (η (.ofMul s))).toMul)⁻¹ : ℂˣ)] :=
  rfl

/-- Characterisation: every `ρ_η` has an abelian character. -/
theorem sl2CharacterVariety.isAbelian_abelianRepOfClass {G : Type*} [Group G]
    (η : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) :
    (sl2CharacterVariety.mk (abelianRepOfClass η)).IsAbelian := by
  refine ⟨abelianRepOfClass η, fun s k l hkl => ?_, rfl⟩
  fin_cases k <;> fin_cases l <;> simp_all [abelianRepOfClass_coe]

/-- Characterisation: the ideal `𝔪_φ` contains `t_s - t_s(φ)` for each `s`. -/
theorem characterTrace_sub_mem_repMaximalIdeal {G : Type*} [Group G]
    (φ : G →* SL(2, ℂ)) (s : G) :
    characterTrace ℂ 2 G s - algebraMap ℂ _ (φ s : Matrix (Fin 2) (Fin 2) ℂ).trace ∈
      repMaximalIdeal φ := by
  change _ ∈ (sl2CharacterVariety.mk φ).asIdeal
  exact characterTrace_sub_mem_mk φ s

/-- Agreement: the ideal `𝔪_φ` is indeed maximal. -/
theorem repMaximalIdeal_isMaximal {G : Type*} [Group G] (φ : G →* SL(2, ℂ)) :
    (repMaximalIdeal φ).IsMaximal :=
  (sl2CharacterVariety.mk φ).isMaximal

/-- Non-instance: when `ρ(1) = diag(2, 1/2)` we have `t(ρ) = 5/2`, so `t - 2` is not in `𝔪_ρ`. -/
theorem characterTrace_sub_two_not_mem_repMaximalIdeal : characterTrace ℂ 2 _
    (Multiplicative.ofAdd (1 : ℤ)) - algebraMap ℂ _ 2 ∉ repMaximalIdeal diagRep := by
  intro hmem
  have hval : sl2CharacterVariety.trace (Multiplicative.ofAdd (1 : ℤ))
      (sl2CharacterVariety.mk diagRep) = 2 := trace_eq_of_sub_mem hmem
  rw [sl2CharacterVariety.trace_mk, trace_diagRep] at hval
  norm_num at hval

/-- Degenerate: `ρ_η` is trivial for `η = 0`. -/
theorem abelianRepOfClass_zero {G : Type*} [Group G] :
    abelianRepOfClass (0 : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = 1 := by
  refine MonoidHom.ext fun s => SpecialLinearGroup.ext _ _ fun k l => ?_
  fin_cases k <;> fin_cases l <;> simp [abelianRepOfClass_coe]

/-- The exponential takes `1/4` to `exp(πi/2)`, that is, to `i`. -/
theorem expQuotInt_quarter : ((expQuotInt (QuotientAddGroup.mk (1 / 4 : ℂ))).toMul : ℂ) =
    Complex.I := by
  have hangle : (1 / 4 : ℂ) * (2 * Real.pi * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
    ring
  have hexp : Complex.exp ((1 / 4 : ℂ) * (2 * Real.pi * Complex.I)) = Complex.I := by
    rw [hangle, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two, one_mul,
      zero_add]
  exact hexp

/-- For the class `1/4` in `H¹(S¹; ℂ/ℤ)`, the generator acts by `diag(i, -i)`. -/
theorem abelianRepOfClass_quarter : (abelianRepOfClass quarterClass (.ofAdd 1) :
    Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, -Complex.I] := by
  have hclass : quarterClass (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))) =
      QuotientAddGroup.mk (1 / 4 : ℂ) :=
    one_smul ℤ _
  have hexp : ((expQuotInt (quarterClass
      (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))))).toMul : ℂ) = Complex.I := by
    rw [hclass, expQuotInt_quarter]
  change !![((expQuotInt (quarterClass
      (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))))).toMul : ℂ), 0;
    0, (((expQuotInt (quarterClass
      (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ))))).toMul)⁻¹ : ℂˣ)] = _
  rw [Units.val_inv_eq_inv_val, hexp, Complex.inv_I]

/-- At the identity holonomy one finds the symplectic bivector
`e₁ ⊗ e₀ - e₀ ⊗ e₁`. -/
theorem holonomyFlat_one : holonomyFlat 1 =
    (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 0 1 : Fin 2 → ℂ)
      - (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [holonomyFlat]
  simp [Fin.sum_univ_two, tmul_sub]

/-- Characterisation (orientation independence): inverting the holonomy exchanges the two odd
tensor factors, with the resulting sign: `(B⁻¹)♭ = -τ(B♭)`. -/
theorem holonomyFlat_inv (B : SL(2, ℂ)) :
    holonomyFlat B⁻¹ = -(TensorProduct.comm ℂ _ _ (holonomyFlat B)) := by
  unfold holonomyFlat
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
  simp [tmul_sub, tmul_smul, Fin.sum_univ_two]
  module

end Skein

local notation "𝕊³" =>
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Skein

/-- A constant loop at an arbitrary point `q` has trace function identically `2`: moving it to the
basepoint gives the neutral class. -/
theorem sl2CharacterVariety.loopTrace_refl {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] (q : Y) (p : sl2CharacterVarietyOfSpace Y) :
    sl2CharacterVariety.loopTrace (Path.refl q) p = 2 := by
  have contract : ∀ {b : Y} (κ : Path b q),
      FundamentalGroup.Concat.mk ((κ.trans (Path.refl q)).trans κ.symm) =
        FundamentalGroup.Concat.mk (Path.refl b) := by
    intro b κ
    -- First drop the constant middle piece, then cancel `κ` against its reverse.
    have H := ((Path.Homotopy.transRefl κ).hcomp (Path.Homotopy.refl κ.symm)).trans
      (Path.Homotopy.reflTransSymm κ).symm
    exact congrArg (fun w => MulOpposite.op (FundamentalGroup.fromPath w)) (Quotient.sound ⟨H⟩)
  rw [sl2CharacterVariety.loopTrace, contract, ← FundamentalGroup.Concat.one_eq_mk_refl,
    sl2CharacterVariety.trace_one]

/-- If the loop `l` never leaves its base point, then its trace function is identically `2`. -/
theorem sl2CharacterVariety.loopTrace_of_forall_eq {Y : Type*} [TopologicalSpace Y]
    [PathConnectedSpace Y] {q : Y} (l : Path q q) (hl : ∀ t, l t = q)
    (p : sl2CharacterVarietyOfSpace Y) : sl2CharacterVariety.loopTrace l p = 2 :=
  (congrFun (sl2CharacterVariety.loopTrace_congr l (Path.refl q) hl) p).trans
    (sl2CharacterVariety.loopTrace_refl q p)

/-- All matrices `ρ_η(s)` are diagonal. -/
theorem isDiag_abelianRepOfClass {G : Type*} [Group G]
    (η : Additive G →+ ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) (s : G) :
    (abelianRepOfClass η s : Matrix (Fin 2) (Fin 2) ℂ).IsDiag := by
  refine fun k l hkl => ?_
  fin_cases k <;> fin_cases l <;> simp_all [abelianRepOfClass_coe]

/-- The representation of `F₂` with `a ↦ !![1, 1; 0, 1]` and `b ↦ !![1, 0; 1, 1]` is
irreducible: the two matrices share no eigenvector. -/
theorem isIrreducibleSL2Rep_unipRep :
    IsIrreducibleSL2Rep unipRep := by
  rintro ⟨u, hu, hev⟩
  obtain ⟨a, ha⟩ := hev (FreeGroup.of 0)
  obtain ⟨b, hb⟩ := hev (FreeGroup.of 1)
  have ha₀ : u 0 + u 1 = a * u 0 := by
    simpa [unipRep, upperUnip, mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
  have ha₁ : u 1 = a * u 1 := by
    simpa [unipRep, upperUnip, mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
  have hb₁ : u 0 + u 1 = b * u 1 := by
    simpa [unipRep, lowerUnip, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 1
  have hmul : u 1 * u 1 = 0 := by linear_combination u 1 * ha₀ - u 0 * ha₁
  have hu₁ : u 1 = 0 := mul_self_eq_zero.1 hmul
  have hu₀ : u 0 = 0 := by linear_combination hb₁ + (b - 1) * hu₁
  exact hu (funext fun k => by fin_cases k <;> simp [hu₀, hu₁])

/-- R5 guard for `trace`: at a character `[φ]` the condition `∃ a, Tr j(s) - a ∈ p` is satisfied
by `a = tr φ(s)`. Moreover, no point `p` admits two such scalars, so `h.choose` is independent of
the choice made. -/
theorem trace_guard_mk {G : Type*} [Group G] (φ : G →* SL(2, ℂ)) (s : G) :
    (∃ a : ℂ, characterTrace ℂ 2 G s - algebraMap ℂ _ a ∈ (sl2CharacterVariety.mk φ).asIdeal) ∧
      ∀ (p : sl2CharacterVariety G) (a b : ℂ),
        characterTrace ℂ 2 G s - algebraMap ℂ _ a ∈ p.asIdeal →
          characterTrace ℂ 2 G s - algebraMap ℂ _ b ∈ p.asIdeal → a = b := by
  refine ⟨⟨_, characterTrace_sub_mem_mk φ s⟩, fun p a b ha hb => ?_⟩
  calc
    a = sl2CharacterVariety.trace s p := (trace_eq_of_sub_mem ha).symm
    _ = b := trace_eq_of_sub_mem hb

/-- For `IsIrreducibleSL2Rep`: it holds for `a ↦ !![1, 1; 0, 1]`,
`b ↦ !![1, 0; 1, 1]`, and fails for the representation `1 ↦ diag(i, -i)` of `ℤ` attached to the
class `1/4`. -/
theorem isIrreducibleSL2Rep_test : IsIrreducibleSL2Rep
      (FreeGroup.lift ![
        (⟨!![1, 1; 0, 1], by norm_num [det_fin_two_of]⟩ : SL(2, ℂ)),
        ⟨!![1, 0; 1, 1], by norm_num [det_fin_two_of]⟩]) ∧
    ¬ IsIrreducibleSL2Rep
      (abelianRepOfClass (π := Multiplicative ℤ) (zmultiplesHom _
        (QuotientAddGroup.mk (1 / 4 : ℂ)))) := by
  constructor
  · exact isIrreducibleSL2Rep_unipRep
  · exact not_isIrreducibleSL2Rep_of_isDiag _ (isDiag_abelianRepOfClass _)

/-- For `trace`, the character of `1 ↦ diag(2, 1/2)` is a point of `X(ℤ)` where the
trace of the generator equals `5/2`. -/
theorem trace_test_diagRep : sl2CharacterVariety.trace (Multiplicative.ofAdd (1 : ℤ))
    (sl2CharacterVariety.mk (zpowersHom SL(2, ℂ)
      ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two_of]⟩)) = 5 / 2 := by
  have hval := sl2CharacterVariety.trace_mk diagRep (Multiplicative.ofAdd (1 : ℤ))
  rw [trace_diagRep] at hval
  exact hval

/-- For `loopTrace`: the constant loop at `1` on the circle has trace function
identically `2`. Since `1` need not be the chosen basepoint, this exercises the conjugation by
a connecting path. -/
theorem loopTrace_test_circle (p : sl2CharacterVarietyOfSpace Circle) :
    sl2CharacterVariety.loopTrace (Path.refl (1 : Circle)) p = 2 :=
  sl2CharacterVariety.loopTrace_refl 1 p

/-- For three copies of the constant loop at `1 ∈ S¹`, the
function `T_h` is everywhere `(-tr I)³ = -8`. -/
theorem multicurveTrace_test_circle (p : sl2CharacterVarietyOfSpace Circle) :
    sl2CharacterVariety.multicurveTrace (fun _ : Fin 3 => Path.refl (1 : Circle)) p = -8 := by
  rw [sl2CharacterVariety.multicurveTrace, Fin.prod_univ_three]
  simp only [sl2CharacterVariety.loopTrace_refl]
  norm_num

/-- For `IsAbelian`: true of the character of `1 ↦ diag(i, -i)` (class `1/4`), false of
the character of the unipotent pair of `F₂`. -/
theorem isAbelian_test : (sl2CharacterVariety.mk
      (abelianRepOfClass (π := Multiplicative ℤ) (zmultiplesHom _
        (QuotientAddGroup.mk (1 / 4 : ℂ))))).IsAbelian ∧
    ¬ (sl2CharacterVariety.mk
      (FreeGroup.lift ![
        (⟨!![1, 1; 0, 1], by norm_num [det_fin_two_of]⟩ : SL(2, ℂ)),
        ⟨!![1, 0; 1, 1], by norm_num [det_fin_two_of]⟩])).IsAbelian := by
  constructor
  · exact sl2CharacterVariety.isAbelian_abelianRepOfClass _
  · exact sl2CharacterVariety.not_isAbelian_unipRep

/-- `IsIrreducible` is true of the character of the unipotent pair of `F₂`, false of
the only character of the trivial group. -/
theorem isIrreducible_test : (sl2CharacterVariety.mk
      (FreeGroup.lift ![
        (⟨!![1, 1; 0, 1], by norm_num [det_fin_two_of]⟩ : SL(2, ℂ)),
        ⟨!![1, 0; 1, 1], by norm_num [det_fin_two_of]⟩])).IsIrreducible ∧
    ¬ (sl2CharacterVariety.mk (1 : Unit →* SL(2, ℂ))).IsIrreducible := by
  constructor
  · exact sl2CharacterVariety.isIrreducible_unipRep
  · exact sl2CharacterVariety.not_isIrreducible_unit _

/-- For `repMaximalIdeal`: let `ρ` be the representation `1 ↦ diag(2, 1/2)` of `ℤ`.
Then `𝔪_ρ` is proper, and it is nonzero because `t - 5/2` lies in it and takes the value `-1/2`
at the trivial character. -/
theorem repMaximalIdeal_test_diagRep : repMaximalIdeal
      (zpowersHom SL(2, ℂ) ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two_of]⟩) ≠ ⊥ ∧
    repMaximalIdeal
      (zpowersHom SL(2, ℂ) ⟨!![2, 0; 0, 1 / 2], by norm_num [det_fin_two_of]⟩) ≠ ⊤ := by
  constructor
  · intro hbot
    have hbot' : repMaximalIdeal diagRep = ⊥ := hbot
    have hzero := characterTrace_sub_mem_repMaximalIdeal diagRep (Multiplicative.ofAdd 1)
    rw [trace_diagRep] at hzero
    change _ ∈ repMaximalIdeal diagRep at hzero
    rw [hbot', Ideal.mem_bot] at hzero
    have hone : sl2CharacterVariety.trace (Multiplicative.ofAdd (1 : ℤ))
        (sl2CharacterVariety.mk (1 : Multiplicative ℤ →* SL(2, ℂ))) = 5 / 2 := by
      apply trace_eq_of_sub_mem
      rw [hzero]
      exact Ideal.zero_mem _
    rw [sl2CharacterVariety.trace_mk, MonoidHom.one_apply] at hone
    rw [SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin] at hone
    norm_num at hone
  · exact (repMaximalIdeal_isMaximal diagRep).ne_top

/-- For `expQuotInt`: the value `e(1/4) = e^{πi/2}` is `i`, and in particular `e(1/4)`
differs from the neutral element. -/
theorem expQuotInt_test_quarter : ((expQuotInt (QuotientAddGroup.mk (1 / 4 : ℂ))).toMul : ℂ) =
      Complex.I ∧ expQuotInt (QuotientAddGroup.mk (1 / 4 : ℂ)) ≠ 0 := by
  constructor
  · exact expQuotInt_quarter
  · intro hzero
    have hI := expQuotInt_quarter
    rw [hzero, toMul_zero, Units.val_one] at hI
    have hre := congrArg Complex.re hI
    simp at hre

/-- Example for `abelianRepOfClass`: the class `ω = 1/4` in `Hom(ℤ, ℂ/ℤ)` gives a `ρ_ω(1)` with
upper-left entry `i`, and hence `ρ_ω` is a nontrivial representation. -/
theorem abelianRepOfClass_test_quarter : (abelianRepOfClass
      (zmultiplesHom _ (QuotientAddGroup.mk (1 / 4 : ℂ))) (Multiplicative.ofAdd (1 : ℤ)) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I ∧
    abelianRepOfClass (π := Multiplicative ℤ) (zmultiplesHom _
      (QuotientAddGroup.mk (1 / 4 : ℂ))) ≠ 1 := by
  have corner := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) abelianRepOfClass_quarter
  have entry : (abelianRepOfClass quarterClass (.ofAdd 1) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      Complex.I := corner
  refine ⟨entry, fun htriv => ?_⟩
  have htriv' : abelianRepOfClass quarterClass = 1 := htriv
  rw [htriv', MonoidHom.one_apply, SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at entry
  have him := congrArg Complex.im entry
  simp at him

/-- For `holonomyFlat` and the unipotent `A = !![1, 1; 0, 1]` one finds
`A♭ = e₀ ⊗ e₀ - e₀ ⊗ e₁ + e₁ ⊗ e₀`. Its coordinate along `e₀ ⊗ e₀` equals `1`, which separates it
from the fallback `0` and from `1♭ = e₁ ⊗ e₀ - e₀ ⊗ e₁`, where that coordinate is `0`. -/
theorem holonomyFlat_test_unip : holonomyFlat
      ⟨!![1, 1; 0, 1], by norm_num [det_fin_two_of]⟩ = (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ
        (Pi.single 0 1 : Fin 2 → ℂ) - (Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ
        (Pi.single 1 1 : Fin 2 → ℂ) + (Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ
        (Pi.single 0 1 : Fin 2 → ℂ) ∧
    TensorProduct.lift
        ((LinearMap.mul ℂ ℂ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0)) (holonomyFlat
      ⟨!![1, 1; 0, 1], by norm_num [det_fin_two_of]⟩) = 1 := by
  -- The coordinate is read off from the expansion, so the expansion is all that is needed.
  refine Iff.mpr (and_iff_left_of_imp fun key => ?coordinate) ?expansion
  case coordinate =>
    rw [key]
    simp
  case expansion =>
    simp [tmul_sub, holonomyFlat, Fin.sum_univ_two]
    abel

end Skein
