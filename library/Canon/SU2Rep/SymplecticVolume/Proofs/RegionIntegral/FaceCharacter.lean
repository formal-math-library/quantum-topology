/-
Characters of the relation of a face integrated over its handles and conjugators.
-/
import Canon.Lemmas.WittenVolume.MatrixAverage
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Coordinates
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Face
import Mathlib.Logic.Function.DependsOn

/-!
# The character of one face

Let the relation of a face be a product of commutators and of conjugates, all the letters of the
commutators and all conjugators being distinct coordinates of a uniform tuple, which nothing else
sees.  Averaging an irreducible representation over these coordinates replaces every commutator by
`d⁻²` and every conjugate of `X` by `tr X / d`.

## Main statements

* `ConjectureProofs.SymplecticVolume.integral_entry_conjProd`: the matrix of a face.
* `ConjectureProofs.SymplecticVolume.integral_trace_conjProd`: the character of a face.
-/

open MeasureTheory Function Set Matrix WittenVolume

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {α G : Type*} [Fintype α] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {d : ℕ} {π : G →* Matrix (Fin d) (Fin d) ℂ}

omit [Fintype α] [Group G] [TopologicalSpace G] [MeasurableSpace G] in
/-- A function which does not see a coordinate is constant in it. -/
theorem apply_update_of_dependsOn [DecidableEq α] {β : Type*} {f : (α → G) → β} {s : Set α}
    (h : DependsOn f s) {v : α} (hv : v ∉ s) (x : α → G) (z : G) : f (update x v z) = f x :=
  h fun a ha => update_of_ne (fun e : a = v => hv (e ▸ ha)) _ _

/-- Averaging over a conjugator. -/
theorem integral_entry_conj_mul (hπ : MatrixIrrep π) (v : α) {X : (α → G) → G}
    {Φ : (α → G) → ℂ} (hX : Continuous X) (hΦ : Continuous Φ) (hXd : DependsOn X {v}ᶜ)
    (hΦd : DependsOn Φ {v}ᶜ) (i k : Fin d) :
    ∫ x, π (x v * X x * (x v)⁻¹) i k * Φ x ∂Measure.pi (fun _ => μ) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i k * (d : ℂ)⁻¹ *
        ∫ x, (π (X x)).trace * Φ x ∂Measure.pi (fun _ => μ) := by
  classical
  rw [integral_eq_integral_update μ v, ← integral_const_mul]
  swap
  · exact ((hπ.continuous.comp (((continuous_apply v).mul hX).mul
      (continuous_apply v).inv)).matrix_elem i k).mul hΦ
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [update_self, apply_update_of_dependsOn hXd (notMem_compl_iff.2 rfl),
    apply_update_of_dependsOn hΦd (notMem_compl_iff.2 rfl), map_mul, integral_mul_const]
  have h := congrFun (congrFun (hπ.matrixAvg_conj μ (π (X x))) i) k
  rw [matrixAvg_apply] at h
  rw [h, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Averaging over a handle. -/
theorem integral_entry_commutator_mul (hπ : MatrixIrrep π) {a b : α} (hab : a ≠ b)
    {Φ : (α → G) → ℂ} (hΦ : Continuous Φ) (hΦd : DependsOn Φ ({a, b} : Set α)ᶜ) (i k : Fin d) :
    ∫ x, π (x a * x b * (x a)⁻¹ * (x b)⁻¹) i k * Φ x ∂Measure.pi (fun _ => μ) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i k * ((d : ℂ) ^ 2)⁻¹ *
        ∫ x, Φ x ∂Measure.pi (fun _ => μ) := by
  classical
  have hπi : Continuous fun g : G => π g⁻¹ := hπ.continuous.comp continuous_inv
  have ha : a ∉ ({a, b} : Set α)ᶜ := notMem_compl_iff.2 (mem_insert a {b})
  have hb : b ∉ ({a, b} : Set α)ᶜ := notMem_compl_iff.2 (mem_insert_of_mem a rfl)
  have hin : ∀ y : G, ∫ z, π (z * y * z⁻¹ * y⁻¹) i k ∂μ =
      (d : ℂ)⁻¹ * ((π y).trace * π y⁻¹ i k) := by
    intro y
    have hc : Continuous fun z => π z * π y * π z⁻¹ :=
      (hπ.continuous.matrix_mul continuous_const).matrix_mul hπi
    have h := congrFun (congrFun ((matrixAvg_mul_const μ (π y⁻¹) _ (integrable_entry μ hc)).trans
      (congrArg (· * π y⁻¹) (hπ.matrixAvg_conj μ (π y)))) i) k
    simp only [matrixAvg_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      ← map_mul] at h
    rw [h]
    ring
  have hstep : ∫ x, π (x a * x b * (x a)⁻¹ * (x b)⁻¹) i k * Φ x ∂Measure.pi (fun _ => μ) =
      ∫ x, (d : ℂ)⁻¹ * ((π (x b)).trace * π (x b)⁻¹ i k) * Φ x ∂Measure.pi (fun _ => μ) := by
    rw [integral_eq_integral_update μ a]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [update_self, update_of_ne hab.symm, apply_update_of_dependsOn hΦd ha,
        integral_mul_const, hin]
    · exact ((hπ.continuous.comp ((((continuous_apply a).mul (continuous_apply b)).mul
        (continuous_apply a).inv).mul (continuous_apply b).inv)).matrix_elem i k).mul hΦ
  rw [hstep, integral_eq_integral_update μ b, ← integral_const_mul]
  swap
  · exact (continuous_const.mul ((hπ.continuous.comp (continuous_apply b)).matrix_trace.mul
      ((hπi.comp (continuous_apply b)).matrix_elem i k))).mul hΦ
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [update_self, apply_update_of_dependsOn hΦd hb, integral_mul_const, integral_const_mul]
  have h := congrFun (congrFun (hπ.matrixAvg_trace_smul_inv μ) i) k
  simp only [matrixAvg_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [h]
  ring

/-- The product of conjugates: of the value at a point of each function by its coordinate. -/
def conjProd (L : List (α × ((α → G) → G))) (x : α → G) : G :=
  (L.map fun p => x p.1 * p.2 x * (x p.1)⁻¹).prod

omit [Fintype α] [TopologicalSpace G] [MeasurableSpace G] in
@[simp] theorem conjProd_cons (p : α × ((α → G) → G)) (L : List (α × ((α → G) → G)))
    (x : α → G) : conjProd (p :: L) x = x p.1 * p.2 x * (x p.1)⁻¹ * conjProd L x := by
  simp [conjProd]

omit [Fintype α] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] in
/-- The product of conjugates is continuous. -/
theorem continuous_conjProd {L : List (α × ((α → G) → G))} (hL : ∀ p ∈ L, Continuous p.2) :
    Continuous (conjProd L) :=
  continuous_list_prod _ fun p hp =>
    (((continuous_apply p.1).mul (hL p hp)).mul (continuous_apply p.1).inv)

omit [Fintype α] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] in
/-- The product of the commutators of pairs of coordinates is continuous. -/
theorem continuous_handlesVal' (H : List (α × α)) :
    Continuous fun x : α → G => handlesVal x H :=
  continuous_list_prod _ fun p _ => by
    unfold handleVal
    fun_prop

/-- The coordinates that the average runs over. -/
def averagedLetters (H : List (α × α)) (L : List (α × ((α → G) → G))) : List α :=
  H.flatMap (fun p => [p.1, p.2]) ++ L.map Prod.fst

omit [Fintype α] [TopologicalSpace G] [MeasurableSpace G] in
/-- The product of conjugates sees the conjugators and what the conjugated functions see. -/
theorem dependsOn_conjProd {L : List (α × ((α → G) → G))} {s : Set α}
    (hs : ∀ p ∈ L, p.1 ∈ s ∧ DependsOn p.2 s) : DependsOn (conjProd L) s := fun x y h => by
  refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
  rw [h p.1 (hs p hp).1, (hs p hp).2 h]

/-- **The matrix of a face.** -/
theorem integral_entry_conjProd (hπ : MatrixIrrep π) :
    ∀ (H : List (α × α)) (L : List (α × ((α → G) → G))) (Φ : (α → G) → ℂ),
    (averagedLetters H L).Nodup → (∀ p ∈ L, Continuous p.2) → Continuous Φ →
    (∀ p ∈ L, DependsOn p.2 {a | a ∈ averagedLetters H L}ᶜ) →
    DependsOn Φ {a | a ∈ averagedLetters H L}ᶜ → ∀ i j : Fin d,
    ∫ x, π (handlesVal x H * conjProd L x) i j * Φ x ∂Measure.pi (fun _ => μ) =
      (1 : Matrix (Fin d) (Fin d) ℂ) i j * ((d : ℂ)⁻¹) ^ (2 * H.length + L.length) *
        ∫ x, (L.map fun p => (π (p.2 x)).trace).prod * Φ x ∂Measure.pi (fun _ => μ)
  | [], [], Φ, _, _, _, _, _, i, j => by
    rcases eq_or_ne i j with rfl | h
    · simp [handlesVal, conjProd]
    · simp [handlesVal, conjProd, h]
  | [], p :: L, Φ, hnd, hLc, hΦ, hLd, hΦd, i, j => by
    simp only [averagedLetters, List.flatMap_nil, List.nil_append, List.map_cons,
      List.nodup_cons] at hnd hLd hΦd
    have hp1 : p.1 ∉ L.map Prod.fst := hnd.1
    set tail : Set α := {a | a ∈ p.1 :: L.map Prod.fst}ᶜ with htail
    have hsub : tail ⊆ {p.1}ᶜ := fun a ha e => ha (List.mem_cons.2 (.inl e))
    have hrest : DependsOn (conjProd L) {p.1}ᶜ := dependsOn_conjProd fun q hq =>
      ⟨fun e => hp1 (e ▸ List.mem_map.2 ⟨q, hq, rfl⟩),
        fun x y h => hLd q (List.mem_cons_of_mem _ hq) fun a ha => h a (hsub ha)⟩
    have hp : ∀ q ∈ L, Continuous q.2 := fun q hq => hLc q (List.mem_cons_of_mem _ hq)
    have hcp : Continuous p.2 := hLc p (List.mem_cons_self ..)
    have hstep : ∀ k, ∫ x, π (x p.1 * p.2 x * (x p.1)⁻¹) i k *
        (π (conjProd L x) k j * Φ x) ∂Measure.pi (fun _ => μ) =
        (1 : Matrix (Fin d) (Fin d) ℂ) i k * (d : ℂ)⁻¹ *
          ∫ x, (π (p.2 x)).trace * (π (conjProd L x) k j * Φ x) ∂Measure.pi (fun _ => μ) :=
      fun k => integral_entry_conj_mul μ hπ p.1 (Φ := fun x => π (conjProd L x) k j * Φ x) hcp
        (((hπ.continuous.comp (continuous_conjProd hp)).matrix_elem k j).mul hΦ)
        (fun x y h => hLd p (List.mem_cons_self ..) fun a ha => h a (hsub ha))
        (fun x y h => by simp only [hrest h, hΦd fun a ha => h a (hsub ha)]) i k
    have hsum : ∫ x, π (handlesVal x [] * conjProd (p :: L) x) i j * Φ x ∂Measure.pi (fun _ => μ) =
        ∑ k, ∫ x, π (x p.1 * p.2 x * (x p.1)⁻¹) i k *
          (π (conjProd L x) k j * Φ x) ∂Measure.pi (fun _ => μ) := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (.of_forall fun x => ?_)
        beta_reduce
        rw [show handlesVal x [] * conjProd (p :: L) x =
          x p.1 * p.2 x * (x p.1)⁻¹ * conjProd L x by simp [handlesVal], map_mul π,
          Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      · exact fun k _ => (((hπ.continuous.comp (((continuous_apply p.1).mul hcp).mul
          (continuous_apply p.1).inv)).matrix_elem i k).mul
          (((hπ.continuous.comp (continuous_conjProd hp)).matrix_elem k j).mul
            hΦ)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hΦ' : Continuous fun x => (π (p.2 x)).trace * Φ x :=
      (hπ.continuous.comp hcp).matrix_trace.mul hΦ
    have hsub' : tail ⊆ {a | a ∈ averagedLetters [] L}ᶜ := fun a ha h =>
      ha (List.mem_cons_of_mem _ (by simpa [averagedLetters] using h))
    have hIH := integral_entry_conjProd hπ [] L (fun x => (π (p.2 x)).trace * Φ x)
      (by simpa [averagedLetters] using hnd.2) hp hΦ'
      (fun q hq x y h => hLd q (List.mem_cons_of_mem _ hq) fun a ha => h a (hsub' ha))
      (fun x y h => by
        simp only [hLd p (List.mem_cons_self ..) fun a ha => h a (hsub' ha),
          hΦd fun a ha => h a (hsub' ha)]) i j
    simp only [handlesVal, List.map_nil, List.prod_nil, one_mul] at hIH
    rw [hsum, Finset.sum_eq_single i (fun k _ hk => by
      rw [hstep, Matrix.one_apply_ne (Ne.symm hk), zero_mul, zero_mul]) (by simp), hstep,
      Matrix.one_apply_eq, one_mul]
    simp only [mul_left_comm (π (p.2 _)).trace]
    rw [hIH]
    simp only [List.map_cons, List.prod_cons, List.length_nil, List.length_cons, mul_zero,
      Nat.zero_add, pow_succ]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  | q :: H, L, Φ, hnd, hLc, hΦ, hLd, hΦd, i, j => by
    have hlet : averagedLetters (q :: H) L = q.1 :: q.2 :: averagedLetters H L := by
      simp [averagedLetters]
    simp only [hlet, List.nodup_cons, List.mem_cons, not_or] at hnd hLd hΦd
    obtain ⟨⟨hq12, hq1⟩, hq2, hnd'⟩ := hnd
    set tail : Set α := {a | a = q.1 ∨ a = q.2 ∨ a ∈ averagedLetters H L}ᶜ with htail
    have hsub : tail ⊆ ({q.1, q.2} : Set α)ᶜ := fun a ha h => ha (h.imp id .inl)
    have hsub' : tail ⊆ {a | a ∈ averagedLetters H L}ᶜ := fun a ha h => ha (.inr (.inr h))
    have hmem : ∀ a ∈ averagedLetters H L, a ∈ ({q.1, q.2} : Set α)ᶜ := fun a ha h => by
      rcases h with rfl | rfl
      exacts [hq1 ha, hq2 ha]
    have hrest : DependsOn (fun x => handlesVal x H * conjProd L x) ({q.1, q.2} : Set α)ᶜ := by
      intro x y h
      refine congrArg₂ (· * ·) (handlesVal_congr fun p hp =>
        ⟨h _ (hmem _ ?_), h _ (hmem _ ?_)⟩)
        (dependsOn_conjProd (fun p hp => ⟨hmem _ ?_,
          fun x y h => hLd p hp fun a ha => h a (hsub ha)⟩) h)
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, List.mem_cons_self ..⟩)
      · exact List.mem_append_left _ (List.mem_flatMap.2
          ⟨p, hp, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩)
      · exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    have hcr : Continuous fun x : α → G => handlesVal x H * conjProd L x :=
      (continuous_handlesVal' H).mul (continuous_conjProd hLc)
    have hce : ∀ k, Continuous fun x : α → G => π (handlesVal x H * conjProd L x) k j * Φ x :=
      fun k => ((hπ.continuous.comp hcr).matrix_elem k j).mul hΦ
    have hstep : ∀ k, ∫ x, π (x q.1 * x q.2 * (x q.1)⁻¹ * (x q.2)⁻¹) i k *
        (π (handlesVal x H * conjProd L x) k j * Φ x) ∂Measure.pi (fun _ => μ) =
        (1 : Matrix (Fin d) (Fin d) ℂ) i k * ((d : ℂ) ^ 2)⁻¹ *
          ∫ x, π (handlesVal x H * conjProd L x) k j * Φ x ∂Measure.pi (fun _ => μ) :=
      fun k => integral_entry_commutator_mul μ hπ hq12
        (Φ := fun x => π (handlesVal x H * conjProd L x) k j * Φ x) (hce k)
        (fun x y h => by
          have hr : handlesVal x H * conjProd L x = handlesVal y H * conjProd L y := hrest h
          simp only [hr, hΦd fun a ha => h a (hsub ha)]) i k
    have hsum : ∫ x, π (handlesVal x (q :: H) * conjProd L x) i j * Φ x ∂Measure.pi (fun _ => μ) =
        ∑ k, ∫ x, π (x q.1 * x q.2 * (x q.1)⁻¹ * (x q.2)⁻¹) i k *
          (π (handlesVal x H * conjProd L x) k j * Φ x) ∂Measure.pi (fun _ => μ) := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (.of_forall fun x => ?_)
        beta_reduce
        rw [show handlesVal x (q :: H) * conjProd L x =
          x q.1 * x q.2 * (x q.1)⁻¹ * (x q.2)⁻¹ * (handlesVal x H * conjProd L x) by
            simp [handlesVal, handleVal, mul_assoc], map_mul, Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      · exact fun k _ => (((hπ.continuous.comp ((((continuous_apply q.1).mul
          (continuous_apply q.2)).mul (continuous_apply q.1).inv).mul
          (continuous_apply q.2).inv)).matrix_elem i k).mul
          (hce k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIH := integral_entry_conjProd hπ H L Φ hnd' hLc hΦ
      (fun p hp x y h => hLd p hp fun a ha => h a (hsub' ha))
      (fun x y h => hΦd fun a ha => h a (hsub' ha)) i j
    rw [hsum, Finset.sum_eq_single i (fun k _ hk => by
      rw [hstep, Matrix.one_apply_ne (Ne.symm hk), zero_mul, zero_mul]) (by simp), hstep,
      Matrix.one_apply_eq, one_mul, hIH, List.length_cons,
      show 2 * (H.length + 1) + L.length = 2 * H.length + L.length + 2 by ring, pow_add, inv_pow,
      inv_pow]
    ring

/-- **The character of a face.** -/
theorem integral_trace_conjProd (hπ : MatrixIrrep π) {H : List (α × α)}
    {L : List (α × ((α → G) → G))} {Φ : (α → G) → ℂ} (hnd : (averagedLetters H L).Nodup)
    (hLc : ∀ p ∈ L, Continuous p.2) (hΦ : Continuous Φ)
    (hLd : ∀ p ∈ L, DependsOn p.2 {a | a ∈ averagedLetters H L}ᶜ)
    (hΦd : DependsOn Φ {a | a ∈ averagedLetters H L}ᶜ) :
    ∫ x, (π (handlesVal x H * conjProd L x)).trace * Φ x ∂Measure.pi (fun _ => μ) =
      (d : ℂ) ^ (1 - 2 * (H.length : ℤ) - L.length) *
        ∫ x, (L.map fun p => (π (p.2 x)).trace).prod * Φ x ∂Measure.pi (fun _ => μ) := by
  have hc : Continuous fun x : α → G => handlesVal x H * conjProd L x :=
    (continuous_handlesVal' H).mul (continuous_conjProd hLc)
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun x => π (handlesVal x H * conjProd L x) i i * Φ x)
        (Measure.pi fun _ => μ) := fun i _ => (((hπ.continuous.comp hc).matrix_elem i i).mul
    hΦ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hint]
  simp only [integral_entry_conjProd μ hπ H L Φ hnd hLc hΦ hLd hΦd, Matrix.one_apply_eq, one_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hπ.pos.ne'
  rw [inv_pow, show (1 : ℤ) - 2 * (H.length : ℤ) - L.length =
      1 + -((2 * H.length + L.length : ℕ) : ℤ) by push_cast; ring,
    zpow_add₀ hd, zpow_one, _root_.zpow_neg, zpow_natCast]

end ConjectureProofs.SymplecticVolume

end
