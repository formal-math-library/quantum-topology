import Canon.Other.Proofs.Lemmas.CharacterVariety.SeedKernel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.LetterTransport
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleClass
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurnLoops

/-!
# The classes of the conjugated letters generate the fundamental group

A loop at the first hole, round it or round it conjugated by the loop across it, carried by the
half turns to every hole and then conjugated by the twists across the holes, gives classes that
generate the fundamental group of the standard surface. A map to the free group that kills the
loops across is unchanged by the twists, so it sends each class to the generator of its hole or
its inverse, in the basis of the carried loops.

## Main results

* `Canon.StandardSurface.exists_turnedHom`: the free group in the basis of the carried loops;
* `Canon.QuantumRep.exists_conjugateClass_eq_inv`: the classes are closed under inverses;
* `Canon.QuantumRep.closure_range_conjugateClass`: they generate;
* `Canon.QuantumRep.map_conjugateClass`: their images in the free group.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon

namespace StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- A map to the free group that sends the loops round the holes to the generators and kills those
across gives one that does this for the loops round the holes carried from the first, and kills
nothing else. -/
theorem exists_turnedHom {W : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g)}
    (hW : ∀ k : Fin g, W ((loops g).x k) = FreeGroup.of k ∧ W ((loops g).s k) = 1) :
    ∃ V : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g),
      (∀ k : Fin g, V (prefixProd (loops g).x (k + 1) * (prefixProd (loops g).x k)⁻¹) =
          FreeGroup.of k ∧ V ((loops g).s k) = 1) ∧
        ∀ γ, W γ ≠ 1 → V γ ≠ 1 := by
  let o : ℕ → FreeGroup (Fin g) := fun l => if h : l < g then FreeGroup.of ⟨l, h⟩ else 1
  let q : ℕ → FreeGroup (Fin g) := fun k => (prefixProd (fun l => (o l)⁻¹) k)⁻¹
  let a : Fin g → FreeGroup (Fin g) := fun k => (q k)⁻¹ * FreeGroup.of k * q k
  let b : Fin g → FreeGroup (Fin g) := fun k => prefixProd o (k + 1) * (prefixProd o k)⁻¹
  have hof : ∀ {l : ℕ} (hl : l < g), o l = FreeGroup.of ⟨l, hl⟩ := fun hl => dif_pos hl
  have ha : ∀ {k : ℕ}, k ≤ g → FreeGroup.lift a (prefixProd o k) = q k := by
    intro k hk
    induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [prefixProd_succ, map_mul, ih (by omega), hof (by omega), FreeGroup.lift_apply_of]
      simp only [a, q, prefixProd_succ, hof (show k < g by omega)]
      group
  have hb : ∀ {k : ℕ}, k ≤ g → FreeGroup.lift b (q k) = prefixProd o k := by
    intro k hk
    induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [show q (k + 1) = o k * q k by simp only [q, prefixProd_succ, mul_inv_rev, inv_inv],
        map_mul, ih (by omega), hof (by omega), FreeGroup.lift_apply_of]
      simp only [b, prefixProd_succ]
      group
  have hba : (FreeGroup.lift b).comp (FreeGroup.lift a) = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun k => by
      show FreeGroup.lift b (FreeGroup.lift a (FreeGroup.of k)) = FreeGroup.of k
      rw [FreeGroup.lift_apply_of]
      simp only [a]
      rw [map_mul, map_mul, map_inv, hb k.isLt.le, FreeGroup.lift_apply_of]
      simp only [b, prefixProd_succ, hof k.isLt]
      group
  have hWo : ∀ {k : ℕ}, k ≤ g → W (prefixProd (loops g).x k) = prefixProd o k := fun {k} hk => by
    rw [map_prefixProd]
    exact prefixProd_congr fun l hl => (hW ⟨l, hl.trans_le hk⟩).1.trans (hof (hl.trans_le hk)).symm
  refine ⟨(FreeGroup.lift a).comp W, fun k => ⟨?_, ?_⟩, fun γ hγ h => hγ ?_⟩
  · rw [MonoidHom.comp_apply, map_mul, map_inv, hWo k.isLt, hWo k.isLt.le, map_mul, map_inv,
      ha k.isLt, ha k.isLt.le]
    simp only [q, prefixProd_succ, hof k.isLt, mul_inv_rev, inv_inv]
    group
  · rw [MonoidHom.comp_apply, (hW k).2, map_one]
  · rw [← MonoidHom.id_apply (FreeGroup (Fin g)) (W γ), ← hba]
    exact (congrArg (FreeGroup.lift b) h).trans (map_one _)

end StandardSurface

namespace QuantumRep

open StandardSurface HandlebodyProfile RegularFunction

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {o : ManifoldOrientation (𝓡 2) M} {x₀ : M}

omit [T2Space M] in
/-- The action of a composite. -/
theorem markedLoopAction_mul (f f' : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M))
    (γ : FundamentalGroup M x₀) :
    markedLoopAction (f * f') γ = markedLoopAction f (markedLoopAction f' γ) := by
  simp only [markedLoopAction, FundamentalGroup.mapOfEq_apply]
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rfl

omit [T2Space M] in
/-- The identity acts as the identity. -/
theorem markedLoopAction_one (γ : FundamentalGroup M x₀) :
    markedLoopAction (1 : markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)) γ = γ := by
  rw [markedLoopAction, FundamentalGroup.mapOfEq_apply]
  induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
  rfl

variable {g : ℕ} {c : Fin g → Bool → FundamentalGroup M x₀}
  {fD : Fin g → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)}

omit [T2Space M] in
/-- If the letters of the two signs have inverse classes, so have their conjugates. -/
theorem exists_conjugateClass_eq_inv (hneg : ∀ i, c i false = (c i true)⁻¹)
    (p : (Fin g × Bool) × List (Fin g × ℤ)) :
    conjugateClass c fD ((p.1.1, !p.1.2), p.2) = (conjugateClass c fD p)⁻¹ := by
  obtain ⟨⟨i, pos⟩, tw⟩ := p
  induction tw with
  | nil => cases pos <;> simp [conjugateClass, hneg]
  | cons kn tw ih =>
    simp only [conjugateClass, List.foldr_cons] at ih ⊢
    rw [ih, map_inv]

end

variable {g : ℕ} {c : Fin g → Bool → FundamentalGroup (Surface g) (base g)}
  {fD : Fin g → markedDiffeomorphismGroup (StandardCollar.orientation g)
    (({base g} : Finset (Surface g)) : Set (Surface g))} {n : ℤ}
  (hfD : ∀ (k : Fin g) x, (fD k : Surface g ≃ₜ Surface g) x = arcTwist g true k.isLt n x)
  (hc : (∀ i : Fin g, c i true = loopAction (holesTurnDiffeo g i.val.succ_pos i.isLt 1)
      (holesTurnDiffeo_base i.val.succ_pos i.isLt 1) ((loops g).x 0)) ∨
    ∀ i : Fin g, c i true = loopAction (holesTurnDiffeo g i.val.succ_pos i.isLt 1)
      (holesTurnDiffeo_base i.val.succ_pos i.isLt 1)
        ((loops g).s 0 * (loops g).x 0 * ((loops g).s 0)⁻¹))

include hfD in
/-- The twists act on the loops as the twists across the holes. -/
theorem markedLoopAction_eq_arcTwist (k : Fin g) (γ : FundamentalGroup (Surface g) (base g)) :
    markedLoopAction (fD k) γ =
      loopAction (arcTwist g true k.isLt n) (arcTwist_base k.isLt n) γ := by
  simp only [markedLoopAction, loopAction]
  congr 2
  exact ContinuousMap.ext (hfD k)

include hc in
/-- The class of a letter in the loops of its hole. -/
theorem letterClass_eq :
    (∀ i : Fin g, c i true = prefixProd (loops g).x i * (loops g).x i *
        (prefixProd (loops g).x i)⁻¹) ∨
      ∀ i : Fin g, c i true = prefixProd (loops g).y i *
        ((loops g).s i * (loops g).x i * ((loops g).s i)⁻¹) * (prefixProd (loops g).y i)⁻¹ := by
  rcases hc with h | h
  · left
    intro i
    rw [h i, loopAction_holesTurnDiffeo_x]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, prefixProd_succ]
  · right
    intro i
    rw [h i, map_mul, map_mul, map_inv, loopAction_holesTurnDiffeo_x,
      loopAction_holesTurnDiffeo_s_eq]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, prefixProd_succ]
    group

include hfD hc in
/-- The classes of the conjugated letters generate the fundamental group. -/
theorem closure_range_conjugateClass (hn : n = 1 ∨ n = -1) :
    Subgroup.closure (range (conjugateClass c fD)) = ⊤ := by
  set H := Subgroup.closure (range (conjugateClass c fD))
  have hmem : ∀ (i : Fin g) (tw : List (Fin g × ℤ)), conjugateClass c fD ((i, true), tw) ∈ H :=
    fun i tw => Subgroup.subset_closure ⟨_, rfl⟩
  have hgen : ∀ l ≤ g, ∀ i < l, (loops g).x i ∈ H ∧ (loops g).s i ∈ H := by
    intro l hl
    induction l with
    | zero => intro i hi; omega
    | succ l ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | heq
      · exact ih (by omega) i hi
      subst i
      have hlt : l < g := hl
      replace ih := ih (by omega)
      have hpre : ∀ (z : ℕ → FundamentalGroup (Surface g) (base g)) (m : ℕ),
          (∀ i < m, z i ∈ H) → prefixProd z m ∈ H := fun z m hz => by
        induction m with
        | zero => exact one_mem H
        | succ m ihm =>
          rw [prefixProd_succ]
          exact mul_mem (ihm fun i hi => hz i (by omega)) (hz m (by omega))
      have hP : prefixProd (loops g).x l ∈ H := hpre _ _ fun i hi => (ih i hi).1
      have hQ : prefixProd (loops g).y l ∈ H := hpre _ _ fun i hi =>
        mul_mem (mul_mem (ih i hi).2 (ih i hi).1) (inv_mem (ih i hi).2)
      -- the twist across the hole on the loops of the first holes
      set T := loopAction (arcTwist g true hlt n) (arcTwist_base hlt n)
      have hTfix : ∀ i < l, T ((loops g).x i) = (loops g).x i ∧
          T ((loops g).s i) = (loops g).s i := fun i hi => by
        rw [(loopAction_arcTwist_front hlt n (hi.trans hlt)).1,
          (loopAction_arcTwist_front hlt n (hi.trans hlt)).2]
        simp [show ¬l < i by omega, show ¬l ≤ i by omega]
      have hTP : T (prefixProd (loops g).x l) = prefixProd (loops g).x l := by
        rw [map_prefixProd]
        exact prefixProd_congr fun i hi => (hTfix i hi).1
      have hTQ : T (prefixProd (loops g).y l) = prefixProd (loops g).y l := by
        rw [map_prefixProd]
        exact prefixProd_congr fun i hi => by
          simp only [Function.comp_apply, Tuple.y, map_mul, map_inv, (hTfix i hi).1,
            (hTfix i hi).2]
      have hTx : T ((loops g).x l) = (loops g).x l * (loops g).s l ^ n := by
        rw [(loopAction_arcTwist_front hlt n hlt).1]; simp
      have hTs : T ((loops g).s l) = (loops g).s l := by
        rw [(loopAction_arcTwist_front hlt n hlt).2]; simp
      have h0 : c ⟨l, hlt⟩ true ∈ H := hmem ⟨l, hlt⟩ []
      have h1 : T (c ⟨l, hlt⟩ true) ∈ H := by
        rw [← markedLoopAction_eq_arcTwist hfD ⟨l, hlt⟩]
        simpa [conjugateClass] using hmem ⟨l, hlt⟩ [(⟨l, hlt⟩, 1)]
      have hpow : (loops g).s l ^ n ∈ H → (loops g).s l ∈ H := fun h => by
        rcases hn with rfl | rfl
        · simpa using h
        · simpa using h
      rcases letterClass_eq hc with h | h <;> have hcl := h ⟨l, hlt⟩ <;> simp only at hcl
      · rw [hcl] at h0
        rw [hcl, map_mul, map_mul, map_inv, hTP, hTx,
          H.mul_mem_cancel_right (inv_mem hP), H.mul_mem_cancel_left hP] at h1
        rw [H.mul_mem_cancel_right (inv_mem hP), H.mul_mem_cancel_left hP] at h0
        exact ⟨h0, hpow ((H.mul_mem_cancel_left h0).1 h1)⟩
      · rw [hcl] at h0
        rw [hcl, map_mul, map_mul, map_inv, hTQ, map_mul, map_mul, map_inv, hTx, hTs,
          H.mul_mem_cancel_right (inv_mem hQ), H.mul_mem_cancel_left hQ] at h1
        rw [H.mul_mem_cancel_right (inv_mem hQ), H.mul_mem_cancel_left hQ] at h0
        have hs : (loops g).s l ∈ H := hpow (by
          have := mul_mem (inv_mem h0) h1
          convert this using 1
          group)
        exact ⟨(H.mul_mem_cancel_left hs).1 ((H.mul_mem_cancel_right (inv_mem hs)).1 h0), hs⟩
  rw [eq_top_iff]
  intro γ _
  obtain ⟨w, rfl⟩ := presentation_surjective (g := g) γ
  have : (presentation g).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← PresentedGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [presentation_of, Tuple.standard]
    have hp := hgen g le_rfl p.1 p.1.isLt
    have hP : prefixProd (loops g).x p.1 ∈ H := by
      have : ∀ m ≤ g, prefixProd (loops g).x m ∈ H := fun m hm => by
        induction m with
        | zero => exact one_mem H
        | succ m ihm =>
          rw [prefixProd_succ]
          exact mul_mem (ihm (by omega)) (hgen g le_rfl m hm).1
      exact this _ p.1.isLt.le
    split_ifs
    · exact mul_mem (mul_mem hP hp.2) (inv_mem hP)
    · exact mul_mem (mul_mem hP hp.1) (inv_mem hP)
  exact this ⟨w, rfl⟩

include hfD hc in
/-- A map to the free group that kills the loops across and sends the carried loops round the
holes to the generators sends every class to that of its letter. -/
theorem map_conjugateClass (hneg : ∀ i, c i false = (c i true)⁻¹)
    {V : FundamentalGroup (Surface g) (base g) →* FreeGroup (Fin g)}
    (hV : ∀ k : Fin g, V (prefixProd (loops g).x (k + 1) * (prefixProd (loops g).x k)⁻¹) =
      FreeGroup.of k ∧ V ((loops g).s k) = 1)
    (p : (Fin g × Bool) × List (Fin g × ℤ)) :
    V (conjugateClass c fD p) =
      (StrandShift.HandleLetter.upper p.1.1 p.1.2 : StrandShift.HandleLetter g).freeImage := by
  have hVs : ∀ l < g, V ((loops g).s l) = 1 := fun l hl => (hV ⟨l, hl⟩).2
  -- the map does not see the twists
  have h1 : ∀ (k : Fin g) γ, V (markedLoopAction (fD k) γ) = V γ := fun k γ => by
    rw [markedLoopAction_eq_arcTwist hfD]
    refine DFunLike.congr_fun (hom_ext_loops (f := V.comp (loopAction (arcTwist g true k.isLt n)
      (arcTwist_base k.isLt n))) (f' := V) (fun l hl => ?_) fun l hl => ?_) γ
    · rw [MonoidHom.comp_apply, (loopAction_arcTwist_front k.isLt n hl).1]
      split_ifs <;> simp only [map_mul, map_inv, map_zpow, hVs k k.isLt, one_zpow, one_mul,
        mul_one, inv_one]
    · rw [MonoidHom.comp_apply, (loopAction_arcTwist_front k.isLt n hl).2]
      split_ifs <;> simp only [map_mul, map_inv, map_zpow, hVs k k.isLt, one_zpow, one_mul,
        mul_one, inv_one]
  have hpow : ∀ (k : Fin g) (m : ℤ) γ, V (markedLoopAction (fD k ^ m) γ) = V γ := by
    intro k m
    induction m using Int.induction_on with
    | zero => intro γ; rw [zpow_zero, markedLoopAction_one]
    | succ m ih => intro γ; rw [zpow_add_one, markedLoopAction_mul, ih, h1]
    | pred m ih =>
      intro γ
      rw [← h1 k, ← markedLoopAction_mul, ← zpow_one_add, show 1 + (-(m : ℤ) - 1) = -m by ring,
        ih]
  have hplain : ∀ i : Fin g, V (c i true) = FreeGroup.of i := fun i => by
    have hy : V (prefixProd (loops g).y i) = V (prefixProd (loops g).x i) := by
      rw [map_prefixProd, map_prefixProd]
      exact prefixProd_congr fun l hl => by
        simp only [Function.comp_apply, Tuple.y, map_mul, map_inv, hVs l (hl.trans i.isLt), one_mul,
          inv_one, mul_one]
    have e := (hV i).1
    rw [prefixProd_succ] at e
    rcases letterClass_eq hc with h | h <;> rw [h i]
    · exact e
    · rw [← e]
      simp only [map_mul, map_inv, hy, hVs i i.isLt, one_mul, inv_one, mul_one]
  obtain ⟨⟨i, pos⟩, tw⟩ := p
  induction tw with
  | nil =>
    cases pos
    · simp [conjugateClass, hneg, hplain, StrandShift.HandleLetter.freeImage]
    · simp [conjugateClass, hplain, StrandShift.HandleLetter.freeImage]
  | cons kn tw ih =>
    simp only [conjugateClass, List.foldr_cons] at ih ⊢
    rw [hpow, ih]

end QuantumRep

end Canon

end
