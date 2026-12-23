/-
An endomorphism of a surface group that fixes traces of twisted representations keeps the sides.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.SideTrace
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.SurfaceGroup
import Canon.QuantumRep.SUn.Representation.Proofs.Kernel.Reduced

/-!
# The two sides of a separating curve

An endomorphism that changes the traces of twisted `SU(n)` representations by scalar factors
carries, up to a conjugation, the free groups on either side of the curve cutting off one handle
to themselves, and there fixes the characters in `SL(2, ℂ)`.

## Main results

* `LowDimensionalTopology.SUn.exists_conj_sides`
* `LowDimensionalTopology.SUn.exists_side_form`
-/

open Matrix LowDimensionalTopology.SUnKernel Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
  Canon.CharacterVariety.CharacterRigidity
open scoped commutatorElement MatrixGroups

noncomputable section

namespace LowDimensionalTopology.SUn

variable {p q : ℕ} {ζ : ℂ}

/-- The curve seen from the first side. -/
theorem map_snd_orientableWord_one :
    FreeGroup.map Prod.snd (orientableWord 1) = handleCommutator := by
  simp [orientableWord, handleCommutator, map_commutatorElement]

/-- The first side in the surface group. -/
theorem mk_sideA (a : FreeGroup (Fin 1 × Fin 2)) :
    PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideA (p + 1) a) =
      firstHandle (p + 1) (FreeGroup.map Prod.snd a) :=
  DFunLike.congr_fun (f := (PresentedGroup.mk {orientableWord (p + 1 + 1)}).comp (sideA (p + 1)))
    (g := (firstHandle (p + 1)).comp (FreeGroup.map Prod.snd))
    (FreeGroup.ext_hom _ _ fun s => by simp [sideA, PresentedGroup.of]) a

/-- The other side in the surface group. -/
theorem mk_sideB (b : FreeGroup (Fin (p + 1) × Fin 2)) :
    PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideB (p + 1) b) = otherHandles (p + 1) b :=
  rfl

/-- The first side is embedded. -/
theorem mk_sideA_injective :
    Function.Injective fun a => PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideA (p + 1) a) :=
  fun a a' h => by
    have h' := firstHandle_injective (Nat.le_add_left 1 p) (by simpa [mk_sideA] using h)
    have hl : ∀ x : FreeGroup (Fin 1 × Fin 2),
        FreeGroup.map (fun i => ((0 : Fin 1), i)) (FreeGroup.map Prod.snd x) = x := fun x => by
      rw [FreeGroup.map.comp]
      exact DFunLike.congr_fun (f := FreeGroup.map _) (g := MonoidHom.id _)
        (FreeGroup.ext_hom _ _ fun s => by
          obtain ⟨i, j⟩ := s
          simp [Subsingleton.elim i 0]) x
    rw [← hl a, h', hl]

/-- The first side is the first handle. -/
theorem exists_mk_sideA {x : SurfaceGroup (p + 1 + 1)} (hx : x ∈ handleSide (p + 1) false) :
    ∃ a, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideA (p + 1) a) = x := by
  obtain ⟨w, rfl⟩ := hx
  refine ⟨FreeGroup.map (fun i => ((0 : Fin 1), i)) w, ?_⟩
  rw [mk_sideA, FreeGroup.map.comp]
  exact congrArg _ (FreeGroup.map.id w)

variable (q ζ) in
/-- The traces of twisted representations at lifts of `x` are multiples of those at some word of
bending degree at most `d`. -/
def TraceDegreeLE (x : SurfaceGroup (p + 1 + 1)) (d : ℕ) : Prop :=
  ∃ w, BendDegreeLE (Fin (q + 1 + 1)) ζ w d ∧ ∀ u, PresentedGroup.mk _ u = x →
    ∃ c : ℂ, ∀ σ : FreeGroup (Fin (p + 1 + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ,
      IsTwistedRep ζ (orientableWord (p + 1 + 1)) σ →
        Matrix.trace (σ u : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) =
          c * Matrix.trace (σ w : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ)

/-- Conjugates have one trace. -/
theorem trace_map_conj {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : FreeGroup ι →* specialUnitaryGroup κ ℂ) (u v : FreeGroup ι) :
    Matrix.trace (σ (v * u * v⁻¹) : Matrix κ κ ℂ) = Matrix.trace (σ u : Matrix κ κ ℂ) := by
  rw [map_mul, map_mul, map_inv]
  show Matrix.trace ((σ v : Matrix κ κ ℂ) * (σ u : Matrix κ κ ℂ) * star (σ v : Matrix κ κ ℂ)) = _
  rw [trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff'.1
    (mem_specialUnitaryGroup_iff.1 (σ v).2).1, one_mul]

/-- The trace degree is a degree for the bending along the separating curve. -/
theorem isDegreeBound_traceDegreeLE (hζ : ζ ^ (q + 1 + 1) = 1)
    {B : Bending (SurfaceGroup (p + 1 + 1))} (hB : B.side = handleSide (p + 1))
    (hcore : B.core = Subgroup.zpowers (firstHandle (p + 1) handleCommutator)) :
    IsDegreeBound B (TraceDegreeLE q ζ) := by
  refine ⟨fun x v d ⟨w, hw, hx⟩ => ⟨w, hw, fun u hu => ?_⟩, fun l d hl hD => ?_⟩
  · obtain ⟨v', rfl⟩ := PresentedGroup.mk_surjective _ v
    obtain ⟨c, hc⟩ := hx (v'⁻¹ * u * v') (by simp [map_mul, map_inv, hu, mul_assoc])
    refine ⟨c, fun σ hσ => ?_⟩
    rw [← hc σ hσ, ← trace_map_conj σ (v'⁻¹ * u * v') v']
    congr 3
    group
  obtain ⟨l', hl', hlen, hprod⟩ : ∃ l' : List (FreeGroup (Fin 1 × Fin 2) ×
      FreeGroup (Fin (p + 1) × Fin 2)),
      (∀ x ∈ l', x.1 ∉ Subgroup.zpowers (Port.SurfaceWord.orientableWord 1) ∧
        x.2 ∉ Subgroup.zpowers (Port.SurfaceWord.orientableWord (p + 1))) ∧
      l'.length = l.length ∧
      PresentedGroup.mk {orientableWord (p + 1 + 1)} (pairsWord l') =
        (l.map fun x => x.1 * x.2).prod := by
    clear hD
    induction l with
    | nil => exact ⟨[], by simp, rfl, by simp [pairsWord]⟩
    | cons x l ih =>
      obtain ⟨l', hl', hlen, hprod⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      obtain ⟨⟨hx1, hx1'⟩, hx2, hx2'⟩ := hl x List.mem_cons_self
      rw [hB] at hx1 hx2
      obtain ⟨a, ha⟩ := exists_mk_sideA hx1
      obtain ⟨b, hb⟩ : x.2 ∈ (otherHandles (p + 1)).range := hx2
      refine ⟨(a, b) :: l', List.forall_mem_cons.2 ⟨⟨fun ⟨k, (hk : _ = a)⟩ => hx1' ?_,
        fun ⟨k, (hk : _ = b)⟩ => hx2' ?_⟩, hl'⟩, by simp [hlen], ?_⟩
      · rw [hcore, ← ha, ← hk, mk_sideA, map_zpow, map_zpow]
        exact ⟨k, congrArg (· ^ k) (congrArg _ map_snd_orientableWord_one.symm)⟩
      · rw [hcore, ← hb, ← hk]
        refine ⟨-k, ?_⟩
        show _ = otherHandles (p + 1) (orientableWord (p + 1) ^ k)
        simp [map_zpow, otherHandles_orientableWord]
      · simp only [pairsWord, List.map_cons, List.prod_cons, map_mul] at hprod ⊢
        rw [hprod, ha, mk_sideB, hb]
  obtain ⟨w, hw, h⟩ := hD
  obtain ⟨c, hc⟩ := h _ hprod
  exact hlen ▸ length_le_of_trace_eq hζ hl' hw c hc

/-- A word of degree at most `d` has degree at most `d + 1`. -/
theorem bendDegreeLE_succ {m : ℕ} {w : FreeGroup (Fin (m + 1) × Fin 2)} {d : ℕ}
    (h : BendDegreeLE (Fin (q + 1 + 1)) ζ w d) :
    BendDegreeLE (Fin (q + 1 + 1)) ζ w (d + 1) := fun i j hij σA σB μ hp hμ => by
  obtain ⟨P, hP, hP'⟩ := h i j hij σA σB μ hp hμ
  refine ⟨P * Polynomial.X ^ 2, Polynomial.natDegree_mul_le.trans ?_, fun t ht T hT => ?_⟩
  · rw [Polynomial.natDegree_X_pow]
    omega
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hP' t ht T hT]
    ring

/-- The twist of a representation by a character of finite order. -/
theorem exists_twist {ι : Type*} (χ : FreeGroup ι →* ℂˣ) (hχ : ∀ x, χ x ^ (q + 1 + 1) = 1)
    (σ : FreeGroup ι →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ) :
    ∃ σ' : FreeGroup ι →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ, ∀ w,
      (σ' w : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) =
        (χ w : ℂ) • (σ w : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) := by
  have hmem : ∀ w, (χ w : ℂ) • (σ w : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) ∈
      specialUnitaryGroup (Fin (q + 1 + 1)) ℂ := fun w => by
    have hn : (χ w : ℂ) ^ (q + 1 + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hχ, Units.val_one]
    obtain ⟨hu, hdet⟩ := mem_specialUnitaryGroup_iff.1 (σ w).2
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.1 hu]
      simp [← starRingEnd_apply, Complex.mul_conj',
        Complex.norm_eq_one_of_pow_eq_one hn (by omega)]
    · rw [det_smul, Fintype.card_fin, hn, hdet, one_mul]
  exact ⟨{ toFun := fun w => ⟨_, hmem w⟩
           map_one' := Subtype.ext (by simp)
           map_mul' := fun v w => Subtype.ext (by simp [smul_smul, mul_comm (χ w : ℂ)]) },
    fun w => rfl⟩

variable {φ : SurfaceGroup (p + 1 + 1) →* SurfaceGroup (p + 1 + 1)}
  (hζ : ζ ^ (q + 1 + 1) = 1) (hφ : TraceFixing (Fin (q + 1 + 1)) ζ (orientableWord (p + 1 + 1)) φ)
include hζ hφ

/-- The endomorphism keeps the values of the characters of order dividing `n` at generators. -/
theorem map_apply_of (χ : SurfaceGroup (p + 1 + 1) →* ℂˣ) (hχ : ∀ x, χ x ^ (q + 1 + 1) = 1)
    (s : Fin (p + 1 + 1) × Fin 2) : χ (φ (PresentedGroup.of s)) = χ (PresentedGroup.of s) := by
  obtain ⟨u, hu⟩ := PresentedGroup.mk_surjective _ (φ (PresentedGroup.of s))
  obtain ⟨c, hc, htr⟩ := hφ (.of s) u hu
  obtain ⟨σ, hσ, hne⟩ :
      ∃ σ : FreeGroup (Fin (p + 1 + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ,
        IsTwistedRep ζ (orientableWord (p + 1 + 1)) σ ∧
          Matrix.trace (σ (.of s) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) ≠ 0 := by
    obtain ⟨i, j⟩ := s
    cases i using Fin.cases with
    | zero =>
      obtain ⟨σA, σB, h, hne⟩ :=
        exists_pair_trace_ne_zero (pA := 0) (pB := p) hζ ((0 : Fin 1), j)
      refine ⟨glueRep σA σB, isTwistedRep_glueRep h, ?_⟩
      rwa [show (FreeGroup.of ((0 : Fin (p + 1 + 1)), j)) =
        sideA (p + 1) (.of ((0 : Fin 1), j)) from rfl, glueRep_sideA]
    | succ i =>
      obtain ⟨σB, σA, h, hne⟩ := exists_pair_trace_ne_zero (pA := p) (pB := 0) hζ (i, j)
      refine ⟨glueRep σA σB, isTwistedRep_glueRep h.symm, ?_⟩
      rwa [show (FreeGroup.of (i.succ, j) : FreeGroup (Fin (p + 1 + 1) × Fin 2)) =
        sideB (p + 1) (.of (i, j)) from rfl, glueRep_sideB]
  obtain ⟨σ', hσ'⟩ := exists_twist (χ.comp (PresentedGroup.mk _)) (fun x => hχ _) σ
  have h2 := htr σ' (by
    rw [IsTwistedRep, hσ', MonoidHom.comp_apply,
      PresentedGroup.one_of_mem (Set.mem_singleton _), map_one, Units.val_one, one_smul]
    exact hσ)
  rw [hσ', hσ', trace_smul, trace_smul, htr σ hσ, MonoidHom.comp_apply, MonoidHom.comp_apply, hu,
    smul_eq_mul, smul_eq_mul] at h2
  change _ = c * ((χ (PresentedGroup.of s) : ℂ) * _) at h2
  refine Units.ext (mul_right_cancel₀ (mul_ne_zero hc hne) ?_)
  linear_combination h2

/-- After a conjugation both sides go to themselves. -/
theorem exists_conj_mapsTo : ∃ v, ∀ s,
    v⁻¹ * φ (PresentedGroup.of s) * v ∈ handleSide (p + 1) (sideOf s) := by
  classical
  obtain ⟨B, hB, hcore⟩ := exists_bending_handles (Nat.le_add_left 1 p)
  have hD := isDegreeBound_traceDegreeLE hζ hB hcore
  have hdeg : ∀ (w : FreeGroup (Fin (p + 1 + 1) × Fin 2)) (d : ℕ),
      BendDegreeLE (Fin (q + 1 + 1)) ζ w d →
        TraceDegreeLE q ζ (φ (PresentedGroup.mk _ w)) d := fun w d hw =>
    ⟨w, hw, fun u hu => by obtain ⟨c, -, h⟩ := hφ w u hu; exact ⟨c, h⟩⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℂˣ, IsPrimitiveRoot (ω : ℂ) (q + 1 + 1) :=
    ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (q + 1 + 1 : ℕ))) (Complex.exp_ne_zero _),
      Complex.isPrimitiveRoot_exp _ (Nat.succ_ne_zero _)⟩
  have hgen : ∀ s, ∃ v a, φ (PresentedGroup.of s) = v * a * v⁻¹ ∧
      B.AvoidsCore (sideOf s) a := by
    intro s
    let χ : SurfaceGroup (p + 1 + 1) →* ℂˣ :=
      PresentedGroup.toGroup (f := fun x => if x = s then ω else 1) fun r hr => by
        rw [Set.mem_singleton_iff.1 hr, orientableWord, map_list_prod, List.map_ofFn]
        refine List.prod_eq_one fun z hz => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz
        simp [map_commutatorElement, commutatorElement_eq_one_iff_commute, Commute.all]
    have hχ : ∀ x, χ x ^ (q + 1 + 1) = 1 := fun x => by
      refine PresentedGroup.generated_by _
        ((powMonoidHom (q + 1 + 1)).comp χ).ker (fun y => ?_) x
      simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, powMonoidHom_apply, χ,
        PresentedGroup.toGroup.of]
      split_ifs
      · exact Units.ext (by simpa using hω.pow_eq_one)
      · exact one_pow _
    have hone : χ (φ (PresentedGroup.of s)) ≠ 1 := by
      rw [map_apply_of hζ hφ χ hχ s]
      simp only [χ, PresentedGroup.toGroup.of]
      exact fun h => hω.ne_one (by omega) (by simpa using congrArg Units.val h)
    obtain ⟨v, e, a, ha, hv⟩ := hD.exists_conj_mem (g := φ (PresentedGroup.of s)) (hdeg _ _ (by
      obtain ⟨i, j⟩ := s
      cases i using Fin.cases with
      | zero => exact bendDegreeLE_sideA (.of ((0 : Fin 1), j))
      | succ i => exact bendDegreeLE_sideB (.of (i, j))))
    have hχa : χ a ≠ 1 := fun h => hone (by rw [hv, map_mul, map_mul, h, mul_one, ← map_mul,
      mul_inv_cancel, map_one])
    obtain rfl : e = sideOf s := by
      by_contra he
      refine hχa (map_eq_one_of_mem_handleSide (f := χ) (fun x hx => ?_) (hB ▸ ha))
      simp only [χ, PresentedGroup.toGroup.of]
      rw [if_neg]
      rintro rfl
      exact he hx.symm
    refine ⟨v, a, hv, ha, fun y _ hy => hχa ?_⟩
    rw [hcore] at hy
    obtain ⟨k, hk⟩ := hy
    have h := congrArg χ hk
    have hc : χ (firstHandle (p + 1) handleCommutator) = 1 := by
      simp [handleCommutator, map_commutatorElement, commutatorElement_eq_one_iff_commute,
        Commute.all]
    simp only [map_zpow, hc, _root_.one_zpow, map_mul, map_inv, mul_inv_cancel_comm] at h
    exact h.symm
  choose v a hv ha using hgen
  have hpair : ∀ s t, TraceDegreeLE q ζ
      (φ (PresentedGroup.of s * PresentedGroup.of t)) 1 → ∃ x ∈ B.side (sideOf s),
        ∃ y ∈ B.side (sideOf t), (v s)⁻¹ * v t = x * y := fun s t h =>
    hD.exists_eq_mul (ha s) (ha t)
      (by simpa [map_mul, hv, mul_assoc] using hD.conj _ (v s)⁻¹ 1 h)
  have hdeg2 : ∀ s t : Fin (p + 1 + 1) × Fin 2,
      BendDegreeLE (Fin (q + 1 + 1)) ζ (FreeGroup.of s * FreeGroup.of t) 1 →
        TraceDegreeLE q ζ (φ (PresentedGroup.of s * PresentedGroup.of t)) 1 := fun s t h => by
    have := hdeg _ 1 h
    rw [map_mul (PresentedGroup.mk _)] at this
    exact this
  have hsame : ∀ s t, sideOf t = sideOf s → (v s)⁻¹ * v t ∈ B.side (sideOf s) := by
    intro s t hst
    obtain ⟨x, hx, y, hy, hxy⟩ := hpair s t (hdeg2 s t (bendDegreeLE_succ (by
      obtain ⟨i, j⟩ := s
      obtain ⟨i', j'⟩ := t
      cases i using Fin.cases with
      | zero =>
        cases i' using Fin.cases with
        | zero =>
          have h := bendDegreeLE_sideA (m := p + 1) (κ := Fin (q + 1 + 1)) (ζ := ζ)
            (.of ((0 : Fin 1), j) * .of ((0 : Fin 1), j'))
          simpa only [sideA, map_mul, FreeGroup.map.of] using h
        | succ i' => simp [sideOf, Fin.succ_ne_zero] at hst
      | succ i =>
        cases i' using Fin.cases with
        | zero => simp [sideOf, Fin.succ_ne_zero] at hst
        | succ i' =>
          have h := bendDegreeLE_sideB (κ := Fin (q + 1 + 1)) (ζ := ζ)
            (.of (i, j) * .of (i', j'))
          simpa only [sideB, map_mul, FreeGroup.map.of, Prod.map_apply, id_eq] using h)))
    exact hxy ▸ mul_mem hx (hst ▸ hy)
  let s₀ : Fin (p + 1 + 1) × Fin 2 := (0, 0)
  let t₀ : Fin (p + 1 + 1) × Fin 2 := (Fin.succ 0, 0)
  have hs₀ : sideOf s₀ = false := rfl
  have ht₀ : sideOf t₀ = true := by simp [sideOf, t₀]
  obtain ⟨x, hx, y, hy, hxy⟩ := hpair s₀ t₀ (hdeg2 s₀ t₀ (by
    have h := bendDegreeLE_pairsWord (κ := Fin (q + 1 + 1)) (ζ := ζ) (d := 1)
      (l := [(FreeGroup.of ((0 : Fin 1), (0 : Fin 2)),
        FreeGroup.of ((0 : Fin (p + 1)), (0 : Fin 2)))]) le_rfl
    simpa [pairsWord, sideA, sideB, s₀, t₀] using h))
  refine ⟨v s₀ * x, fun s => ?_⟩
  have hV : (v s₀ * x)⁻¹ * v s ∈ B.side (sideOf s) := by
    cases h : sideOf s
    · rw [show (v s₀ * x)⁻¹ * v s = x⁻¹ * ((v s₀)⁻¹ * v s) by group]
      exact mul_mem (inv_mem (hs₀ ▸ hx)) (hs₀ ▸ hsame s₀ s (h.trans hs₀.symm))
    · rw [show (v s₀ * x)⁻¹ * v s = x⁻¹ * ((v s₀)⁻¹ * v t₀) * ((v t₀)⁻¹ * v s) by group, hxy,
        inv_mul_cancel_left]
      exact mul_mem (ht₀ ▸ hy) (ht₀ ▸ hsame t₀ s (h.trans ht₀.symm))
  rw [← hB, hv s, show (v s₀ * x)⁻¹ * (v s * a s * (v s)⁻¹) * (v s₀ * x) =
    (v s₀ * x)⁻¹ * v s * a s * ((v s₀ * x)⁻¹ * v s)⁻¹ by group]
  exact mul_mem (mul_mem hV (ha s).1) (inv_mem hV)

/-- **The two sides.**  Up to a conjugation the endomorphism is given by endomorphisms of the two
free groups, which fix the characters in `SL(2, ℂ)` and send the curve to a power of itself. -/
theorem exists_conj_sides : ∃ (v : SurfaceGroup (p + 1 + 1))
    (θA : FreeGroup (Fin 1 × Fin 2) →* FreeGroup (Fin 1 × Fin 2))
    (θB : FreeGroup (Fin (p + 1) × Fin 2) →* FreeGroup (Fin (p + 1) × Fin 2)) (N : ℤ),
    (∀ a, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideA (p + 1) (θA a)) =
        v⁻¹ * φ (PresentedGroup.mk _ (sideA (p + 1) a)) * v) ∧
      (∀ b, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideB (p + 1) (θB b)) =
        v⁻¹ * φ (PresentedGroup.mk _ (sideB (p + 1) b)) * v) ∧
      FixesCharacters θA ∧ FixesCharacters θB ∧
      θA (orientableWord 1) = orientableWord 1 ^ N ∧
      θB (orientableWord (p + 1)) = orientableWord (p + 1) ^ N := by
  obtain ⟨v, hv⟩ := exists_conj_mapsTo hζ hφ
  set ψ := (MulAut.conj v⁻¹).toMonoidHom.comp φ
  have hψ : ∀ x, ψ x = v⁻¹ * φ x * v := fun x => by simp [ψ]
  have hψt : TraceFixing (Fin (q + 1 + 1)) ζ (orientableWord (p + 1 + 1)) ψ := hφ.conj _
  choose tA htA using fun s : Fin 1 × Fin 2 => exists_mk_sideA (p := p)
    (x := ψ (PresentedGroup.of ((0 : Fin (p + 1 + 1)), s.2)))
    (by rw [hψ]; exact hv ((0 : Fin (p + 1 + 1)), s.2))
  choose tB htB using fun s : Fin (p + 1) × Fin 2 =>
    show ∃ b, otherHandles (p + 1) b = ψ (PresentedGroup.of (s.1.succ, s.2)) by
      have h := hψ _ ▸ hv (s.1.succ, s.2)
      rw [sideOf, decide_eq_true (Fin.succ_ne_zero s.1)] at h
      exact h
  set θA := FreeGroup.lift tA
  set θB := FreeGroup.lift tB
  have hA : ∀ a, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideA (p + 1) (θA a)) =
      ψ (PresentedGroup.mk _ (sideA (p + 1) a)) := DFunLike.congr_fun
    (f := ((PresentedGroup.mk _).comp (sideA (p + 1))).comp θA)
    (g := ψ.comp ((PresentedGroup.mk _).comp (sideA (p + 1))))
    (FreeGroup.ext_hom _ _ fun s => by
      simp only [θA, MonoidHom.comp_apply, FreeGroup.lift_apply_of, htA]
      simp [sideA, PresentedGroup.of])
  have hB : ∀ b, PresentedGroup.mk {orientableWord (p + 1 + 1)} (sideB (p + 1) (θB b)) =
      ψ (PresentedGroup.mk _ (sideB (p + 1) b)) := DFunLike.congr_fun
    (f := ((PresentedGroup.mk _).comp (sideB (p + 1))).comp θB)
    (g := ψ.comp ((PresentedGroup.mk _).comp (sideB (p + 1))))
    (FreeGroup.ext_hom _ _ fun s => by
      simp only [θB, MonoidHom.comp_apply, FreeGroup.lift_apply_of, mk_sideB, htB]
      rfl)
  have hfixA : FixesCharacters θA := fun σ a => by
    refine sTr_eq_of_pair_trace (pA := 0) (pB := p) hζ ?_ σ
    obtain ⟨c, -, h⟩ := hψt (sideA (p + 1) a) (sideA (p + 1) (θA a)) (hA a)
    refine ⟨c, fun σA σB hp => ?_⟩
    simpa using h _ (isTwistedRep_glueRep hp)
  have hfixB : FixesCharacters θB := fun σ b => by
    refine sTr_eq_of_pair_trace (pA := p) (pB := 0) hζ ?_ σ
    obtain ⟨c, -, h⟩ := hψt (sideB (p + 1) b) (sideB (p + 1) (θB b)) (hB b)
    refine ⟨c, fun σB σA hp => ?_⟩
    simpa using h _ (isTwistedRep_glueRep hp.symm)
  set C := firstHandle (p + 1) handleCommutator
  have hCA : PresentedGroup.mk {orientableWord (p + 1 + 1)}
      (sideA (p + 1) (orientableWord 1)) = C := by
    rw [mk_sideA, map_snd_orientableWord_one]
  have hCB : otherHandles (p + 1) (orientableWord (p + 1)) = C⁻¹ := otherHandles_orientableWord
  obtain ⟨B, hside, hcore⟩ := exists_bending_handles (Nat.le_add_left 1 p)
  obtain ⟨N, hN⟩ : ψ C ∈ Subgroup.zpowers C := by
    refine hcore ▸ ⟨hside ▸ ⟨FreeGroup.map Prod.snd (θA (orientableWord 1)), ?_⟩,
      hside ▸ ⟨(θB (orientableWord (p + 1)))⁻¹, ?_⟩⟩
    · rw [← mk_sideA, hA, hCA]
    · rw [map_inv, ← mk_sideB, hB, mk_sideB, hCB, map_inv, inv_inv]
  refine ⟨v, θA, θB, N, fun a => (hA a).trans (hψ _), fun b => (hB b).trans (hψ _),
    hfixA, hfixB, mk_sideA_injective (p := p) ?_, otherHandles_injective ?_⟩
  · simp only [hA, hCA, map_zpow, ← hN]
  · rw [← mk_sideB, hB, mk_sideB, hCB, map_inv, map_zpow, hCB, _root_.inv_zpow', ← hN]
    simp

omit hζ hφ in
/-- A character fixing endomorphism of one side that sends the curve to a power of itself is
conjugation by a power of the curve, after the inversion of the two generators for one handle. -/
theorem exists_side_form {k : ℕ} {θ : FreeGroup (Fin (k + 1) × Fin 2) →*
    FreeGroup (Fin (k + 1) × Fin 2)} (hθ : FixesCharacters θ) {N : ℤ}
    (hN : θ (orientableWord (k + 1)) = orientableWord (k + 1) ^ N) :
    ∃ j : ℤ, (∀ x, θ x = orientableWord (k + 1) ^ j * x * (orientableWord (k + 1) ^ j)⁻¹) ∨
      (k = 0 ∧ ∀ s, θ (.of s) = orientableWord (k + 1) ^ j * (.of (0, 1) * .of (0, 0)) *
        (.of s)⁻¹ * (orientableWord (k + 1) ^ j * (.of (0, 1) * .of (0, 0)))⁻¹) := by
  let e := FreeGroup.freeGroupCongr (finProdFinEquiv (m := k + 1) (n := 2))
  obtain ⟨w₀, ε, hε, h3, hw₀⟩ := exists_conj_freeGroup (n := (k + 1) * 2) (by omega)
    (θ := (e.toMonoidHom.comp θ).comp e.symm.toMonoidHom) fun σ u => by
      simpa using hθ (σ.comp e.toMonoidHom) (e.symm u)
  set w := e.symm w₀
  have hw : ∀ s, θ (.of s) = w * .of s ^ ε * w⁻¹ := fun s => by
    have hof : ∀ i, e.symm (.of i) = .of (finProdFinEquiv.symm i) := fun i => by simp [e]
    have h := congrArg e.symm (hw₀ (finProdFinEquiv s))
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, map_mul,
      map_inv, map_zpow, hof, Equiv.symm_apply_apply] at h
    exact h
  set c := orientableWord (k + 1) with hc
  obtain ⟨hcomm, hpow⟩ := commutator_centralizer (c := c) (x := ((0 : Fin (k + 1)), (0 : Fin 2)))
    (y := (0, 1)) (by simp) fun H _ f hf => lift_orientableWord_succ f fun j i =>
      hf _ (by simp [Fin.succ_ne_zero]) (by simp [Fin.succ_ne_zero])
  have key : ∀ z, θ c = z * c * z⁻¹ → ∃ j : ℤ, c ^ j = z := fun z hz => by
    obtain rfl := hpow z N (hz.symm.trans hN)
    rw [hz, zpow_one] at hN
    exact hcomm z (commute_iff_eq _ _ |>.2 (mul_inv_eq_iff_eq_mul.1 hN))
  rcases hε with rfl | rfl
  · simp only [zpow_one] at hw
    have hθw : ∀ x, θ x = w * x * w⁻¹ := DFunLike.congr_fun (f := θ)
      (g := (MulAut.conj w).toMonoidHom) (FreeGroup.ext_hom _ _ fun s => by simp [hw])
    obtain ⟨j, hj⟩ := key w (hθw c)
    exact ⟨j, .inl fun x => by rw [hj, hθw]⟩
  · obtain rfl : k = 0 := by
      by_contra hk
      simpa using h3 (by omega)
    simp only [_root_.zpow_neg, zpow_one] at hw
    set x : FreeGroup (Fin 1 × Fin 2) := .of (0, 0) with hx
    set y : FreeGroup (Fin 1 × Fin 2) := .of (0, 1) with hy
    obtain ⟨j, hj⟩ := key (w * (y * x)⁻¹) (by
      rw [show c = ⁅x, y⁆ by simp [hc, orientableWord, x, y], map_commutatorElement, hx, hy, hw, hw,
        commutatorElement_def, commutatorElement_def]
      group)
    exact ⟨j, .inr ⟨rfl, fun s => by rw [hw, hj, inv_mul_cancel_right]⟩⟩

end LowDimensionalTopology.SUn
