import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.LetterList

/-!
# Letters at a subset of the sites

The compression of a product of letters does not see sites that no letter visits. The alternating
sum, over the subsets of `U`, of the products that keep of the letters at `U` only those at the
subset starts with `h ^ |U|`: with the first fact this makes each coefficient of a compressed
product polynomial in the number of sites of a kind.
-/

noncomputable section

open Matrix PowerSeries Finset
open scoped Matrix.Norms.L2Operator Kronecker

namespace Canon.LoopOperator

section Mobius

variable {R : Type*} [Ring R] {α τ : Type*} [DecidableEq τ]

/-- The product that keeps, of the letters tagged in `U`, those tagged in `V`. -/
def keepProd (G : α → R⟦X⟧) (tag : α → Option τ) (U V : Finset τ) (l : List α) : R⟦X⟧ :=
  ((l.filter fun x => match tag x with
    | none => true
    | some t => decide (t ∉ U ∨ t ∈ V)).map G).prod

/-- The alternating sum of the products over the subsets of `U`. -/
def alternatingProd (G : α → R⟦X⟧) (tag : α → Option τ) (U : Finset τ) (l : List α) : R⟦X⟧ :=
  ∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card) • keepProd G tag U V l

/-- The alternating sum starts with `h ^ |U|` when each tagged letter is `1 + O(h)`. -/
theorem coeff_alternatingProd (G : α → R⟦X⟧) (tag : α → Option τ)
    (hG : ∀ x, tag x ≠ none → constantCoeff (G x) = 1) :
    ∀ (l : List α) (U : Finset τ) (d : ℕ), d < U.card → coeff d (alternatingProd G tag U l) = 0
  | [], U, d, hd => by
    have h : ∑ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card) = 0 := by
      have hne : U ≠ ∅ := fun e => by simp [e] at hd
      have h0 := Finset.sum_powerset_neg_one_pow_card (x := U)
      rw [if_neg hne] at h0
      have e : ∀ V ∈ U.powerset, (-1 : ℤ) ^ (U.card - V.card) =
          (-1) ^ U.card * (-1) ^ V.card := fun V hV => by
        have hle := Finset.card_le_card (Finset.mem_powerset.1 hV)
        rw [← pow_add, show U.card + V.card = U.card - V.card + 2 * V.card by omega, pow_add,
          pow_mul, neg_one_sq, one_pow, mul_one]
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, h0, mul_zero]
    simp only [alternatingProd, keepProd, List.filter_nil, List.map_nil, List.prod_nil,
      ← Finset.sum_smul, h, zero_smul, map_zero]
  | x :: l, U, d, hd => by
    have ih := coeff_alternatingProd G tag hG l
    by_cases hx : ∃ t, tag x = some t ∧ t ∈ U
    · obtain ⟨t, ht, htU⟩ := hx
      have hk : ∀ V, keepProd G tag U V (x :: l) =
          (if t ∈ V then G x else 1) * keepProd G tag U V l := fun V => by
        by_cases hV : t ∈ V <;> simp [keepProd, ht, hV, htU]
      have e : alternatingProd G tag U (x :: l) = alternatingProd G tag U l +
          (G x - 1) * alternatingProd G tag (U.erase t) l := by
        have hin : ∑ V ∈ U.powerset.filter (t ∈ ·),
              (-1 : ℤ) ^ (U.card - V.card) • keepProd G tag U V l =
            alternatingProd G tag (U.erase t) l := by
          refine Finset.sum_bij' (fun V _ => V.erase t) (fun V _ => insert t V) ?_ ?_ ?_ ?_ ?_
          · intro V hV
            simp only [mem_filter, mem_powerset] at hV ⊢
            exact Finset.erase_subset_erase _ hV.1
          · intro V hV
            simp only [mem_filter, mem_powerset] at hV ⊢
            exact ⟨Finset.insert_subset htU (hV.trans (Finset.erase_subset _ _)),
              Finset.mem_insert_self _ _⟩
          · intro V hV
            exact Finset.insert_erase (mem_filter.1 hV).2
          · intro V hV
            refine Finset.erase_insert fun h => ?_
            exact Finset.notMem_erase t U (mem_powerset.1 hV h)
          · intro V hV
            obtain ⟨hVU, htV⟩ := mem_filter.1 hV
            have hVU' := mem_powerset.1 hVU
            rw [Finset.card_erase_of_mem htU, Finset.card_erase_of_mem htV]
            congr 1
            · congr 1
              have := Finset.card_pos.2 ⟨t, htV⟩
              have := Finset.card_le_card hVU'
              omega
            · refine congrArg (fun l : List α => (l.map G).prod) (List.filter_congr fun y _ => ?_)
              rcases tag y with _ | u
              · rfl
              · rcases eq_or_ne u t with rfl | hu
                · simp [htV]
                · simp [hu, Finset.mem_erase]
        simp only [alternatingProd, hk] at hin ⊢
        rw [← hin, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun V _ => ?_
        by_cases hV : t ∈ V <;> simp [hV, sub_mul, mul_smul_comm, -zsmul_eq_mul]
        rw [← smul_add, add_sub_cancel]
      have h1 := Finset.card_erase_of_mem htU
      rw [e, map_add, ih U d hd, zero_add, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := mem_antidiagonal.1 hp
      rcases Nat.eq_zero_or_pos p.1 with h | h
      · simp [h, hG x (by simp [ht])]
      · rw [ih (U.erase t) p.2 (by omega), mul_zero]
    · have hk : ∀ V, keepProd G tag U V (x :: l) = G x * keepProd G tag U V l := fun V => by
        rcases ht : tag x with _ | t
        · simp [keepProd, ht]
        · have : t ∉ U := fun h => hx ⟨t, ht, h⟩
          simp [keepProd, ht, this]
      have e : alternatingProd G tag U (x :: l) = G x * alternatingProd G tag U l := by
        simp [alternatingProd, hk, Finset.mul_sum, mul_smul_comm, -zsmul_eq_mul]
      rw [e, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have := mem_antidiagonal.1 hp
      rw [ih U p.2 (by omega), mul_zero]

end Mobius

variable {k : ℕ} {σ σ' P : Type*} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

/-- A letter at renamed sites. -/
def Letter.relabel (f : σ' → σ) : Letter k σ' P → Letter k σ P :=
  Sum.map id fun x => (x.1, f x.2.1, x.2.2)

variable (v : σ → Bool → ℂ) (f : σ' → σ)

/-- The map that appends the vectors of the sites outside the range of `f`. -/
def appendOutside (k : ℕ) :
    Matrix (LoopState k × (σ → Bool)) (LoopState k × (σ' → Bool)) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 ∧ x.2 ∘ f = y.2 then
    ∏ s ∈ univ.filter (fun s => ∀ t, f t ≠ s), v s (x.2 s) else 0

variable {v f}

omit [DecidableEq σ'] in
/-- Appending at the outside is isometric. -/
theorem conjTranspose_appendOutside_mul_self (hv : ∀ s, star (v s) ⬝ᵥ v s = 1)
    (hf : f.Injective) : (appendOutside v f k)ᴴ * appendOutside v f k = 1 := by
  classical
  ext ⟨a, g⟩ ⟨b, g'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, appendOutside, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases h : a = b ∧ g = g'
  · obtain ⟨rfl, rfl⟩ := h
    rw [Matrix.one_apply_eq, Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    have key : ∀ x : σ → Bool, (if x ∘ f = g then ∏ s ∈ univ.filter (fun s => ∀ t, f t ≠ s),
        star (v s (x s)) * v s (x s) else 0) =
        ∏ s, (if h : ∃ t, f t = s then (if x s = g h.choose then (1 : ℂ) else 0)
          else star (v s (x s)) * v s (x s)) := by
      intro x
      by_cases hx : x ∘ f = g
      · rw [if_pos hx, Finset.prod_filter]
        refine prod_congr rfl fun s _ => ?_
        by_cases hs : ∃ t, f t = s
        · rw [dif_pos hs, if_neg (by simpa using hs), if_pos]
          rw [← hx, Function.comp_apply, hs.choose_spec]
        · rw [dif_neg hs, if_pos (by simpa using hs)]
      · rw [if_neg hx]
        obtain ⟨t, ht⟩ : ∃ t, x (f t) ≠ g t := by
          by_contra! hc
          exact hx (funext hc)
        symm
        refine Finset.prod_eq_zero (mem_univ (f t)) ?_
        have hs : ∃ u, f u = f t := ⟨t, rfl⟩
        rw [dif_pos hs, if_neg]
        rwa [hf hs.choose_spec]
    calc _ = ∑ x : σ → Bool, (if x ∘ f = g then ∏ s ∈ univ.filter (fun s => ∀ t, f t ≠ s),
          star (v s (x s)) * v s (x s) else 0) := sum_congr rfl fun x _ => by
            by_cases hx : x ∘ f = g <;> simp [hx, star_prod, prod_mul_distrib]
      _ = ∏ s, ∑ b : Bool, (if h : ∃ t, f t = s then (if b = g h.choose then (1 : ℂ) else 0)
            else star (v s b) * v s b) := by
          rw [Fintype.prod_sum]; exact sum_congr rfl fun x _ => key x
      _ = 1 := Finset.prod_eq_one fun s _ => by
          by_cases hs : ∃ t, f t = s
          · simp only [dif_pos hs]; simp
          · simp only [dif_neg hs]; exact hv s
  · rw [Matrix.one_apply_ne (by simpa [Prod.ext_iff] using h)]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : c = a ∧ x ∘ f = g
    · by_cases h2 : c = b ∧ x ∘ f = g'
      · exact absurd ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩ h
      · simp [h2]
    · simp [h1]

/-- Constants pass through appending at the outside. -/
theorem constHom_mul_appendOutside (a : Matrix (LoopState k) (LoopState k) ℂ) :
    constHom σ a * appendOutside v f k = appendOutside v f k * constHom σ' a := by
  ext ⟨c, x⟩ ⟨b, g⟩
  show ((a ⊗ₖ (1 : Matrix (σ → Bool) (σ → Bool) ℂ)) * appendOutside v f k) (c, x) (b, g) =
    (appendOutside v f k * (a ⊗ₖ (1 : Matrix (σ' → Bool) (σ' → Bool) ℂ))) (c, x) (b, g)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, appendOutside, Matrix.one_apply, ite_and,
    mul_comm]
  exact (Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)).trans (by simp)

/-- Site operators pass through appending at the outside. -/
theorem siteHom_mul_appendOutside (hf : f.Injective) (s : σ') (E : Matrix Bool Bool ℂ) :
    siteHom (LoopState k) (f s) E * appendOutside v f k =
      appendOutside v f k * siteHom (LoopState k) s E := by
  classical
  ext ⟨c, x⟩ ⟨b, g⟩
  show (((1 : Matrix (LoopState k) (LoopState k) ℂ) ⊗ₖ slotMap ℂ (f s) E) *
      appendOutside v f k) (c, x) (b, g) = (appendOutside v f k *
    ((1 : Matrix (LoopState k) (LoopState k) ℂ) ⊗ₖ slotMap ℂ s E)) (c, x) (b, g)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  by_cases hcb : c = b
  · subst hcb
    rw [Finset.sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp),
      Finset.sum_eq_single c (fun d _ hd => by simp [hd]) (by simp)]
    simp only [Matrix.one_apply_eq, one_mul, appendOutside, Matrix.of_apply, true_and, slotMap,
      ite_mul, zero_mul]
    rw [sum_ite_update, Finset.sum_eq_single (x ∘ f) (fun g' _ hg' => by simp [Ne.symm hg'])
        (by simp)]
    rw [if_pos rfl]
    simp only [Function.update_comp_eq_of_injective x hf s, Function.update_self,
      Function.comp_apply]
    have hout : ∀ y : Bool, ∏ r ∈ univ.filter (fun r => ∀ t, f t ≠ r),
        v r (Function.update x (f s) y r) =
          ∏ r ∈ univ.filter (fun r => ∀ t, f t ≠ r), v r (x r) := fun y =>
      prod_congr rfl fun r hr => by
        rw [Function.update_of_ne fun e => (mem_filter.1 hr).2 s e.symm]
    simp only [hout, mul_ite, mul_zero]
    by_cases hg : Function.update (x ∘ f) s (g s) = g
    · rw [if_pos hg, Finset.sum_eq_single (g s) (fun y _ hy => ?_) (by simp), if_pos hg, mul_comm]
      rw [if_neg]
      exact fun e => hy (by simpa using congrFun e s)
    · rw [if_neg hg]
      refine Finset.sum_eq_zero fun y _ => if_neg fun e => hg ?_
      rw [show g s = y by simpa using (congrFun e s).symm]
      exact e
  · refine (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun y _ => ?_).trans
      (Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun y _ => ?_).symm <;>
    · by_cases hd : c = d
      · subst hd; simp [appendOutside, hcb]
      · simp [appendOutside, hd, Matrix.one_apply]

/-- The appended product factors through appending at the outside. -/
theorem appendOutside_mul_appendState (hf : f.Injective) :
    appendOutside v f k * appendState (v ∘ f) (LoopState k) = appendState v (LoopState k) := by
  classical
  ext ⟨c, x⟩ b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, appendOutside, appendState, Matrix.of_apply]
  rw [Finset.sum_eq_single c (fun d _ hd => by simp [Ne.symm hd]) (by simp),
    Finset.sum_eq_single (x ∘ f) (fun g' _ hg' => by simp [Ne.symm hg']) (by simp)]
  by_cases h : c = b
  · simp only [and_self, if_true, h, Function.comp_apply]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun s => ∀ t, f t ≠ s)
        (f := fun s => v s (x s))]
    congr 1
    rw [← Finset.prod_image (f := fun s => v s (x s)) hf.injOn]
    refine prod_congr (Finset.ext fun s => ?_) fun _ _ => rfl
    simp
  · simp [h]

/-- A letter at renamed sites passes through appending at the outside. -/
theorem letterSeries_relabel_mul (hf : f.Injective)
    (Λ : P → Matrix (Bool × Bool) (Bool × Bool) ℂ⟦X⟧) (x : Letter k σ' P) (d : ℕ) :
    coeff d (letterSeries Λ (x.relabel f)) * appendOutside v f k =
      appendOutside v f k * coeff d (letterSeries Λ x) := by
  rcases x with Q | ⟨a, s, p⟩
  · rw [coeff_letterSeries_inl, show Letter.relabel f (Sum.inl Q : Letter k σ' P) = .inl Q from rfl,
      coeff_letterSeries_inl, constHom_mul_appendOutside]
  · rw [coeff_letterSeries_inr, show Letter.relabel f (Sum.inr (a, s, p) : Letter k σ' P) =
      .inr (a, f s, p) from rfl, coeff_letterSeries_inr]
    simp only [pairOperator, Fintype.sum_bool, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      siteHom_mul_appendOutside hf]
    simp only [← Matrix.mul_assoc, constHom_mul_appendOutside]

/-- The compression of a product of letters does not see the sites that they do not visit. -/
theorem compress_prod_relabel (hv : ∀ s, star (v s) ⬝ᵥ v s = 1) (hf : f.Injective)
    (Λ : P → Matrix (Bool × Bool) (Bool × Bool) ℂ⟦X⟧) (l : List (Letter k σ' P)) (d : ℕ) :
    compress v (coeff d ((l.map fun x => letterSeries Λ (x.relabel f)).prod)) =
      compress (v ∘ f) (coeff d ((l.map (letterSeries Λ)).prod)) := by
  have hW : ∀ (l : List (Letter k σ' P)) (d : ℕ),
      coeff d ((l.map fun x => letterSeries Λ (x.relabel f)).prod) * appendOutside v f k =
        appendOutside v f k * coeff d ((l.map (letterSeries Λ)).prod) := by
    intro l
    induction l with
    | nil =>
      intro d
      simp only [List.map_nil, List.prod_nil, coeff_one]
      split_ifs <;> simp
    | cons x l ih =>
      intro d
      simp only [List.map_cons, List.prod_cons, coeff_mul, Matrix.sum_mul, Matrix.mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, letterSeries_relabel_mul hf, Matrix.mul_assoc]
  rw [compress, compress, ← appendOutside_mul_appendState (v := v) (k := k) hf,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (coeff d _) (appendOutside v f k), hW, Matrix.mul_assoc
      (appendOutside v f k),
    ← Matrix.mul_assoc _ (appendOutside v f k), conjTranspose_appendOutside_mul_self hv hf,
    Matrix.one_mul]

end Canon.LoopOperator
