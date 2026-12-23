import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabStrands
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceExchange
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CrossingBand
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EmbeddedValue
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Juxtaposition
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Product

/-!
# The value of an exchange of strands

The band of strands that exchange their places by passing on two sides, those flagged `true`
nearer to the eye, has a matrix that turns the face functional at the row of the ends below into
that at the row on top.

## Main results

* `Canon.QuantumTrace.faceValue_slabValue_exchange`
-/

noncomputable section

open Set Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {m m' : ℕ}

/-- Two permutations side by side. -/
def juxtaposePerm (π : Equiv.Perm (Fin m)) (π' : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m + m')) :=
  finSumFinEquiv.permCongr (π.sumCongr π')

@[simp] lemma juxtaposePerm_castAdd (π : Equiv.Perm (Fin m)) (π' : Equiv.Perm (Fin m'))
    (i : Fin m) :
    juxtaposePerm π π' (Fin.castAdd m' i) = Fin.castAdd m' (π i) := by
  simp [juxtaposePerm, Equiv.permCongr_apply]

@[simp] lemma juxtaposePerm_natAdd (π : Equiv.Perm (Fin m)) (π' : Equiv.Perm (Fin m'))
    (i : Fin m') : juxtaposePerm π π' (Fin.natAdd m i) = Fin.natAdd m (π' i) := by
  simp [juxtaposePerm, Equiv.permCongr_apply]

namespace IsExchange

variable {π : Equiv.Perm (Fin m)} {π' : Equiv.Perm (Fin m')} {σ : Fin m → Bool}
  {σ' : Fin m' → Bool}

/-- Exchanges side by side are exchanges. -/
lemma beside (h : IsExchange π σ) (h' : IsExchange π' σ') :
    IsExchange (juxtaposePerm π π') (Fin.append σ σ') := by
  intro i j hij hlt
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      have h₁ := Fin.lt_def.1 hij
      have h₂ := Fin.lt_def.1 hlt
      simp only [juxtaposePerm_castAdd, Fin.val_castAdd] at h₁ h₂
      simpa using h i j (Fin.lt_def.2 h₁) (Fin.lt_def.2 h₂)
    | right j =>
      have := Fin.lt_def.1 hlt
      simp only [juxtaposePerm_castAdd, juxtaposePerm_natAdd, Fin.val_castAdd,
        Fin.val_natAdd] at this
      omega
  | right i => induction j using Fin.addCases with
    | left j =>
      have := Fin.lt_def.1 hij
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    | right j =>
      have h₁ := Fin.lt_def.1 hij
      have h₂ := Fin.lt_def.1 hlt
      simp only [juxtaposePerm_natAdd, Fin.val_natAdd, Nat.add_lt_add_iff_left] at h₁ h₂
      simpa using h' i j (Fin.lt_def.2 h₁) (Fin.lt_def.2 h₂)

end IsExchange

/-- The strands of an exchange stay between the first and the last standard point. -/
lemma braidStrandX_mem (π : Equiv.Perm (Fin m)) (i : Fin m) (t : ℝ) :
    1 ≤ braidStrandX π i t ∧ braidStrandX π i t ≤ m := by
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ (π i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  have h1' : ((π i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (π i).isLt
  obtain ⟨hτ, hτ'⟩ := braidProfile_mem 1 t
  simp only [braidStrandX]
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left h1' hτ, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hτ'),
      mul_nonneg hτ h0', mul_nonneg (sub_nonneg.2 hτ') h0]


/-- The strands of two exchanges side by side are those of the exchanges, the second moved past
the first. -/
theorem besideShift_braidStrand (π : Equiv.Perm (Fin m)) (π' : Equiv.Perm (Fin m')) (K : ℝ)
    (σ : Fin m → Bool) (σ' : Fin m' → Bool) :
    besideShift (fun _ => (m : ℝ))
        (strandCurve (braidStrandX π) (braidStrandY K σ), fun _ _ => sightVector)
        (strandCurve (braidStrandX π') (braidStrandY K σ'), fun _ _ => sightVector) =
      (strandCurve (braidStrandX (juxtaposePerm π π'))
          (braidStrandY K (Fin.append σ σ')), fun _ _ => sightVector) := by
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · rcases c with i | i
    · funext t
      induction i using Fin.addCases with
      | left i =>
        refine (congrFun (besideCurve_arc_left _ _ i) t).trans ?_
        ext j
        fin_cases j <;> simp [strandCurve, braidStrandX, braidStrandY, Fin.append_left]
      | right i =>
        refine (congrFun (besideCurve_arc_right _ _ i) t).trans ?_
        ext j
        fin_cases j <;>
          simp [strandCurve, braidStrandX, braidStrandY, levelShift, Fin.append_right]
        ring
    · exact i.elim0
  · rcases c with i | i
    · funext t
      induction i using Fin.addCases with
      | left i => exact congrFun (besideCurve_arc_left _ _ i) t
      | right i =>
        refine (congrFun (besideCurve_arc_right _ _ i) t).trans ?_
        ext j
        fin_cases j <;> simp [levelShiftField, sightVector]
    · exact i.elim0

/-- The ends of two exchanges side by side. -/
lemma besideEnds_permEnds (π : Equiv.Perm (Fin m)) (π' : Equiv.Perm (Fin m')) :
    besideEnds (permEnds π) (permEnds π') = permEnds (juxtaposePerm π π') := by
  refine Equiv.ext fun ⟨i, b⟩ => ?_
  induction i using Fin.addCases with
  | left i => fin_cases b <;> simp
  | right i => fin_cases b <;> simp

namespace QuantumTrace

open Tangle UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A]
  (W : RowWeights ω A) {π π' : Equiv.Perm (Fin m)} {σ : Fin m → Bool} {K : ℝ}

/-- Strands that exchange nothing have the matrix one. -/
theorem slabValue_braidStrand_refl (σ : Fin m → Bool) (hK : 0 < K) :
    slabValue ω (permEnds (Equiv.refl (Fin m)))
      (strandCurve (braidStrandX (Equiv.refl (Fin m))) (braidStrandY K σ),
        fun _ _ => sightVector) = 1 := by
  set h := ((IsExchange.refl σ).isPushedStrands hK).isStraightBand
  have hg : h.tangle.IsGeneric := (IsExchange.refl σ).isGeneric hK
  have hx : ∀ (i : Fin m) t, braidStrandX (Equiv.refl (Fin m)) i t = (i : ℕ) + 1 := fun i t => by
    simp [braidStrandX]
  have hinj : ∀ p q, p.2 ∈ h.tangle.domain p.1 → q.2 ∈ h.tangle.domain q.1 →
      h.tangle.Meets p q → p = q := by
    rintro ⟨i | i, t⟩ ⟨j | j, u⟩ _ _ he <;> try exact Fin.elim0 (by assumption)
    change ((!₂[braidStrandX _ i t, braidStrandY K σ i t, t] : E) 0,
        (!₂[braidStrandX _ i t, braidStrandY K σ i t, t] : E) 2) =
      ((!₂[braidStrandX _ j u, braidStrandY K σ j u, u] : E) 0,
        (!₂[braidStrandX _ j u, braidStrandY K σ j u, u] : E) 2) at he
    have e₀ := congrArg Prod.fst he
    have e₁ := congrArg Prod.snd he
    simp at e₀ e₁
    have e₂ := (hx i t).symm.trans (e₀.trans (hx j u))
    obtain rfl : i = j := Fin.ext (by exact_mod_cast add_right_cancel e₂)
    rw [e₁]
  have hF : HasTurns (T := h.tangle)
      (strandCurve (braidStrandX (Equiv.refl (Fin m))) (braidStrandY K σ))
      (fun _ _ => sightVector) (∑ _i : Fin m, 0) := by
    refine Tangle.hasTurns_of_angle (T := h.tangle) (show IsEmpty (Fin 0) from inferInstance)
      (fun _ _ => Real.pi / 2) (fun _ => 0) (fun _ => continuousOn_const) (fun _ => rfl)
      (fun _ => by simp) (fun i t ht => ?_) (fun _ t _ => ⟨0, by simp⟩)
    exact h.frontProjection_deriv_ne_zero hg (.inl i) ht
  rw [slabValue_eq_weightMatrix ω h hg hinj (PlanarMatching.id m) (fun i => rfl) hF]
  simp [PlanarMatching.weightMatrix_id]

/-- The matrix of a product of exchanges is the product of the matrices. -/
theorem slabValue_braidStrand_trans (h : IsExchange π σ) (h' : IsExchange π' (σ ∘ π.symm))
    (hc : IsExchange (π.trans π') σ) (hK : 0 < K) :
    slabValue ω (permEnds (π.trans π'))
        (strandCurve (braidStrandX (π.trans π')) (braidStrandY K σ), fun _ _ => sightVector) =
      slabValue ω (permEnds π)
          (strandCurve (braidStrandX π) (braidStrandY K σ), fun _ _ => sightVector) *
        slabValue ω (permEnds π') (strandCurve (braidStrandX π') (braidStrandY K (σ ∘ π.symm)),
          fun _ _ => sightVector) := by
  rw [slabValue_eq_of_homotopic ω (h.slabHomotopic_stack h' hc hK)]
  exact slabValue_eq_mul ω (h.isPushedStrands hK).isStraightBand
    (h'.isPushedStrands hK).isStraightBand
    ((h.isPushedStrands hK).stack (h'.isPushedStrands hK)).isStraightBand (h.isGeneric hK)
    (h'.isGeneric hK)
    (slabFramedPoints_stackStrand (h.isPushedStrands hK).toIsStrands
      (h'.isPushedStrands hK).toIsStrands)

/-- The strands of exchanges side by side turn the rows side by side. -/
theorem faceValue_slabValue_beside {π' : Equiv.Perm (Fin m')}
    {E : Fin m → Bool × ℤˣ} {E' : Fin m' → Bool × ℤˣ}
    (h : IsExchange π fun j => (E j).1) (h' : IsExchange π' fun j => (E' j).1) (hK : 0 < K)
    (hv : ∀ t, faceValue W (slabValue ω (permEnds π)
        (strandCurve (braidStrandX π) (braidStrandY K fun j => (E j).1), fun _ _ => sightVector))
      t (E ∘ π.symm) = faceValue W 1 t E)
    (hv' : ∀ t, faceValue W (slabValue ω (permEnds π')
        (strandCurve (braidStrandX π') (braidStrandY K fun j => (E' j).1), fun _ _ => sightVector))
      t (E' ∘ π'.symm) = faceValue W 1 t E') (t : Fin (m + m') → ℤˣ) :
    faceValue W (slabValue ω (permEnds (juxtaposePerm π π'))
        (strandCurve (braidStrandX (juxtaposePerm π π'))
          (braidStrandY K fun j => (Fin.append E E' j).1), fun _ _ => sightVector))
      t (Fin.append E E' ∘ (juxtaposePerm π π').symm) = faceValue W 1 t (Fin.append E E') := by
  have hrow : Fin.append E E' ∘ (juxtaposePerm π π').symm =
      Fin.append (E ∘ π.symm) (E' ∘ π'.symm) := by
    funext j
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨j, rfl⟩ := π.surjective j
      rw [comp_apply, ← juxtaposePerm_castAdd π π' j, Equiv.symm_apply_apply, juxtaposePerm_castAdd]
      simp
    | right j =>
      obtain ⟨j, rfl⟩ := π'.surjective j
      rw [comp_apply, ← juxtaposePerm_natAdd π π' j, Equiv.symm_apply_apply, juxtaposePerm_natAdd]
      simp
  have hflag : (fun j => (Fin.append E E' j).1) =
      Fin.append (fun j => (E j).1) fun j => (E' j).1 := by
    funext j
    induction j using Fin.addCases <;> simp
  have hl : IsLeftOf (strandCurve (braidStrandX π) (braidStrandY K fun j => (E j).1))
      (levelShift (fun _ => (m : ℝ))
        (strandCurve (braidStrandX π') (braidStrandY K fun j => (E' j).1))) := by
    rintro (i | i) (j | j) s - u - - <;> try exact Fin.elim0 (by assumption)
    simp [strandCurve, levelShift]
    linarith [(braidStrandX_mem π i s).2, (braidStrandX_mem π' j u).1]
  rw [hrow, hflag]
  refine faceValue_exchange_append W (fun s s' u u' => ?_) hv hv' t
  rw [← besideShift_braidStrand, ← besideEnds_permEnds]
  exact slabValue_besideShift ω contDiff_const (h.isPushedStrands hK).isStraightBand
    (h'.isPushedStrands hK).isStraightBand hl s s' u u'

/-- One crossing between neighbours turns their rows. -/
theorem faceValue_slabValue_swap {r i : ℕ} (E : Fin (i + (2 + r)) → Bool × ℤˣ)
    (h0 : (E (Fin.natAdd i (Fin.castAdd r 0))).1 = false)
    (h1 : (E (Fin.natAdd i (Fin.castAdd r 1))).1 = true) (hK : 0 < K)
    (t : Fin (i + (2 + r)) → ℤˣ) :
    faceValue W (slabValue ω
        (permEnds (juxtaposePerm (Equiv.refl (Fin i))
          (juxtaposePerm (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin r)))))
        (strandCurve (braidStrandX (juxtaposePerm (Equiv.refl (Fin i))
            (juxtaposePerm (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin r)))))
          (braidStrandY K fun j => (E j).1), fun _ _ => sightVector))
      t (E ∘ (juxtaposePerm (Equiv.refl (Fin i))
          (juxtaposePerm (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin r)))).symm) =
      faceValue W 1 t E := by
  have hid : ∀ {k : ℕ} (F : Fin k → Bool × ℤˣ) (t : Fin k → ℤˣ),
      faceValue W (slabValue ω (permEnds (Equiv.refl (Fin k)))
        (strandCurve (braidStrandX (Equiv.refl (Fin k))) (braidStrandY K fun j => (F j).1),
          fun _ _ => sightVector)) t (F ∘ (Equiv.refl (Fin k)).symm) = faceValue W 1 t F :=
    fun F t => by rw [slabValue_braidStrand_refl _ hK]; rfl
  obtain ⟨E₁, E₂, rfl⟩ : ∃ E₁ E₂, E = Fin.append E₁ E₂ := ⟨_, _, (Fin.append_castAdd_natAdd).symm⟩
  obtain ⟨E₃, E₄, rfl⟩ : ∃ E₃ E₄, E₂ = Fin.append E₃ E₄ :=
    ⟨_, _, (Fin.append_castAdd_natAdd).symm⟩
  simp only [Fin.append_right, Fin.append_left] at h0 h1
  have h2 : IsExchange (Equiv.swap (0 : Fin 2) 1) fun j => (E₃ j).1 := fun a b hab _ => by
    fin_cases a <;> fin_cases b <;> simp at hab
    exact ⟨h0, h1⟩
  refine faceValue_slabValue_beside W (IsExchange.refl _) ?_ hK (hid E₁) (fun t => ?_) t
  · have := h2.beside (IsExchange.refl fun j => (E₄ j).1)
    convert this using 2 with j
    induction j using Fin.addCases <;> simp
  refine faceValue_slabValue_beside W h2 (IsExchange.refl _) hK (fun t => ?_) (hid E₄) t
  rw [slabValue_swap ω h0 h1 hK]
  have e₁ : E₃ = ![(false, (E₃ 0).2), (true, (E₃ 1).2)] := by
    funext j
    fin_cases j <;> exact Prod.ext (by assumption) rfl
  have e₂ : E₃ ∘ (Equiv.swap (0 : Fin 2) 1).symm = ![(true, (E₃ 1).2), (false, (E₃ 0).2)] := by
    funext j
    fin_cases j
    exacts [Prod.ext h1 rfl, Prod.ext h0 rfl]
  rw [e₂, faceValue_singleCrossing]
  exact congrArg (faceValue W 1 t) e₁.symm

/-- **The value of an exchange.** The matrix of the strands that exchange a row of ends turns the
face functional at this row into that at the exchanged one. -/
theorem faceValue_slabValue_exchange (E : Fin m → Bool × ℤˣ)
    (hπ : IsExchange π fun j => (E j).1) (hK : 0 < K) (t : Fin m → ℤˣ) :
    faceValue W (slabValue ω (permEnds π)
        (strandCurve (braidStrandX π) (braidStrandY K fun j => (E j).1), fun _ _ => sightVector))
      t (E ∘ π.symm) = faceValue W 1 t E := by
  induction hN : ∑ i : Fin m, (i : ℕ) * ((π i).rev : ℕ) using Nat.strong_induction_on
    generalizing π E t with
  | _ N ih =>
  by_cases hmono : StrictMono π
  · obtain rfl : π = Equiv.refl (Fin m) := by
      refine Equiv.ext fun i => congrFun (hmono.range_inj strictMono_id |>.1 ?_) i
      rw [π.surjective.range_eq, range_id]
    rw [slabValue_braidStrand_refl _ hK]
    rfl
  obtain _ | k := m
  · exact absurd (fun a => a.elim0) hmono
  obtain ⟨j, hj⟩ : ∃ j : Fin k, ¬π j.castSucc < π j.succ := by
    simpa [Fin.strictMono_iff_lt_succ] using hmono
  have hlt : π j.succ < π j.castSucc :=
    lt_of_le_of_ne (not_lt.1 hj) (π.injective.ne Fin.castSucc_lt_succ.ne')
  obtain ⟨h0, h1⟩ := hπ _ _ Fin.castSucc_lt_succ hlt
  set s := Equiv.swap j.castSucc j.succ with hs
  have hs' : π = s.trans (s.trans π) := Equiv.ext fun i => by simp [hs]
  have hs₁ : IsExchange s fun i => (E i).1 := by
    intro a b hab hlt'
    obtain ⟨rfl, rfl⟩ : a = j.castSucc ∧ b = j.succ := by
      rw [Fin.lt_def] at hab hlt'
      simp only [hs, Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at hlt' ⊢
      split_ifs at hlt' <;> omega
    exact ⟨h0, h1⟩
  have hs₂ : IsExchange (s.trans π) ((fun i => (E i).1) ∘ s.symm) := by
    intro a b hab hlt'
    simp only [Equiv.trans_apply, hs, Equiv.symm_swap, comp_apply] at hlt' ⊢
    refine hπ _ _ ?_ hlt'
    by_contra hle
    obtain ⟨rfl, rfl⟩ : a = j.castSucc ∧ b = j.succ := by
      rw [Fin.lt_def] at hab hle
      simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at hle ⊢
      split_ifs at hle <;> omega
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt'
    exact hlt.not_gt hlt'
  have hsum : ∑ i : Fin (k + 1), (i : ℕ) * ((s.trans π i).rev : ℕ) <
      ∑ i : Fin (k + 1), (i : ℕ) * ((π i).rev : ℕ) := by
    have hsplit : ∀ f : Fin (k + 1) → ℕ, ∑ i, f i =
        f j.castSucc + (f j.succ + ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ, f i) :=
      fun f => by
        rw [Finset.add_sum_erase _ _ (Finset.mem_erase.2
          ⟨Fin.castSucc_lt_succ.ne', Finset.mem_univ _⟩),
          Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    rw [hsplit, hsplit fun i => (i : ℕ) * ((π i).rev : ℕ),
      Finset.sum_congr (g := fun i : Fin (k + 1) => (i : ℕ) * ((π i).rev : ℕ)) rfl fun i hi => by
        simp only [Finset.mem_erase] at hi
        simp [hs, Equiv.swap_apply_of_ne_of_ne hi.2.1 hi.1]]
    simp only [Equiv.trans_apply, hs, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Fin.val_castSucc, Fin.val_succ, Nat.add_mul, one_mul]
    have := Fin.rev_lt_rev.2 hlt
    omega
  generalize hρ : s.trans π = ρ at hs₂ hsum
  obtain rfl : π = s.trans ρ := by rw [← hρ]; exact hs'
  have hrest := fun u => ih _ (hN ▸ hsum) (E ∘ s.symm) hs₂ u rfl
  rw [slabValue_braidStrand_trans hs₁ hs₂ hπ hK]
  refine faceValue_exchange_trans W (E' := E ∘ s.symm) (fun u => ?_) hrest t
  obtain ⟨r, hr⟩ : ∃ r, k + 1 = (j : ℕ) + (2 + r) := ⟨k - 1 - j, by omega⟩
  have key : ∀ (n : ℕ) (hn : k + 1 = n) (p : Equiv.Perm (Fin n)),
      (∀ i, p (Fin.cast hn i) = Fin.cast hn (s i)) →
      (∀ (F : Fin n → Bool × ℤˣ), (∀ i, F (Fin.cast hn i) = E i) → ∀ u,
        faceValue W (slabValue ω (permEnds p)
          (strandCurve (braidStrandX p) (braidStrandY K fun j => (F j).1), fun _ _ => sightVector))
          u (F ∘ p.symm) = faceValue W 1 u F) →
      faceValue W (slabValue ω (permEnds s)
        (strandCurve (braidStrandX s) (braidStrandY K fun i => (E i).1), fun _ _ => sightVector))
        u (E ∘ s.symm) = faceValue W 1 u E := by
    rintro n rfl p hp hF
    obtain rfl : p = s := Equiv.ext hp
    exact hF E (fun _ => rfl) u
  refine key _ hr (juxtaposePerm (Equiv.refl (Fin (j : ℕ)))
    (juxtaposePerm (Equiv.swap (0 : Fin 2) 1) (Equiv.refl (Fin r)))) (fun i => ?_) fun F hF u =>
      faceValue_slabValue_swap W F ?_ ?_ hK u
  · obtain ⟨i, rfl⟩ := (finCongr hr.symm).surjective i
    refine Fin.ext ?_
    induction i using Fin.addCases with
    | left i =>
      simp [hs, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
      split_ifs <;> omega
    | right i => induction i using Fin.addCases with
      | left i =>
        fin_cases i <;> simp [hs, Equiv.swap_apply_def, Fin.ext_iff]
      | right i =>
        simp [hs, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
        omega
  · rw [show Fin.natAdd (j : ℕ) (Fin.castAdd r (0 : Fin 2)) = Fin.cast hr j.castSucc from
      Fin.ext (by simp), hF]
    exact h0
  · rw [show Fin.natAdd (j : ℕ) (Fin.castAdd r (1 : Fin 2)) = Fin.cast hr j.succ from
      Fin.ext (by simp), hF]
    exact h1

end QuantumTrace

end Canon
