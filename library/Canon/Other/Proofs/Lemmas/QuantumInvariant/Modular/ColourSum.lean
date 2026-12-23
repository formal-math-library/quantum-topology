import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace
import Canon.Other.Proofs.Lemmas.StateSum.Resolution
import Canon.Other.Proofs.Lemmas.StateSum.SimpleFamily

/-!
# Closed words are linear in the colour of each component

If all places of a label lie on one component of a closed word, the trace of the word is additive
in the colour of that label. With a complete family of simple objects it is the sum over
colourings by members of the family, weighted by the multiplicities. So two weighted families of
colours with the same class have the same weighted sums of closed words.

## Main results

* `Canon.BraidLine.catTrace_act_eq_sum`
* `Canon.BraidLine.closedTrace_eq_sum_finrank`
* `Canon.BraidLine.sum_prod_mul_closedTrace_eq`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

universe w v u w' i i'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {α : Type w'} {f : α → C}

section Additive

variable [Preadditive C] [MonoidalPreadditive C] [PivotalCategory C]

/-- **A component of a closed word taken apart.** If the colour of the label `b` is the sum of the
parts `g x b`, the other labels keep their colours, and all places of `b` lie on the orbit of one
of them, then the trace of the closed word is the sum of those in the parts. -/
theorem catTrace_act_eq_sum {ι : Type*} [Fintype ι] (g : ι → α → C)
    (φ : ∀ x c, f c ⟶ g x c) (ψ : ∀ x c, g x c ⟶ f c) {b : α}
    (hsplit : ∀ x c, ψ x c ≫ φ x c = 𝟙 (g x c))
    (hone : ∀ x c, c ≠ b → φ x c ≫ ψ x c = 𝟙 (f c))
    (hsum : ∑ x, φ x b ≫ ψ x b = 𝟙 (f b)) {L : List α} {v : List (ℕ × Bool)}
    (hv : ∀ y ∈ v, y.1 + 1 < L.length) (htop : top L v = L) {i₀ : ℕ} (hi₀ : L[i₀]? = some b)
    (hcyc : ∀ i, L[i]? = some b → ∃ k : ℕ, ((posPerm v)⁻¹ ^ k) i₀ = i) :
    catTrace (act f L v ≫ eqToHom (congrArg (tensorList f) htop)) =
      ∑ x, catTrace (act (g x) L v ≫ eqToHom (congrArg (tensorList (g x)) htop)) := by
  classical
  set σ := posPerm v
  set W := act f L v ≫ eqToHom (congrArg (tensorList f) htop)
  have pull : ∀ {h h' : α → C} (e : ℕ → ∀ c, h c ⟶ h' c),
      lineMap L e ≫ act h' L v ≫ eqToHom (congrArg (tensorList h') htop) =
        (act h L v ≫ eqToHom (congrArg (tensorList h) htop)) ≫ lineMap L (e ∘ σ.symm) := by
    intro h h' e
    rw [← Category.assoc, lineMap_act L v hv e, Category.assoc, ← lineMap_eqToHom htop,
      ← Category.assoc]
  let P : ι → ∀ c, f c ⟶ f c := fun x c => φ x c ≫ ψ x c
  have hP : ∀ x c, P x c ≫ P x c = P x c := fun x c => by
    simp only [P, Category.assoc, reassoc_of% hsplit x c]
  let single : ι → ℕ → ℕ → ∀ c, f c ⟶ f c := fun x y j c => if j = y then P x c else 𝟙 (f c)
  let e : Finset ℕ → ι → ℕ → ∀ c, f c ⟶ f c := fun S x j c => if j ∈ S then P x c else 𝟙 (f c)
  have hmul : ∀ (x : ι) (y : ℕ) (S : Finset ℕ),
      lineMap L (single x y) ≫ lineMap L (e S x) = lineMap L (e (insert y S) x) ∧
        lineMap L (e S x) ≫ lineMap L (single x y) = lineMap L (e (insert y S) x) := by
    intro x y S
    rw [lineMap_comp, lineMap_comp]
    constructor <;> refine lineMap_congr L fun j c _ => ?_ <;>
      by_cases h₁ : j = y <;> by_cases h₂ : j ∈ S <;> simp [single, e, h₁, h₂]
    all_goals subst h₁; simp [h₂, hP]
  have hW : ∀ (x : ι) (y : ℕ),
      W ≫ lineMap L (single x y) = lineMap L (single x (σ.symm y)) ≫ W := by
    intro x y
    rw [pull (single x (σ.symm y))]
    congr 1
    exact lineMap_congr L fun j c _ => by simp [single]
  -- an idempotent above the word is carried round to the place before
  have step : ∀ (x : ι) (S : Finset ℕ) (y : ℕ), y ∈ S →
      catTrace (lineMap L (e S x) ≫ W) = catTrace (lineMap L (e (insert (σ⁻¹ y) S) x) ≫ W) := by
    intro x S y hy
    conv_lhs => rw [← Finset.insert_eq_self.2 hy, ← (hmul x y S).1, Category.assoc,
      catTrace_comp_comm, Category.assoc, hW]
    rw [← Category.assoc, (hmul x _ S).2]
    rfl
  let orbit : ℕ → Finset ℕ := fun n => (Finset.range (n + 1)).image fun i => (σ⁻¹ ^ i) i₀
  have main : ∀ n, catTrace W = ∑ x, catTrace (lineMap L (e (orbit n) x) ≫ W) := by
    intro n
    induction n with
    | zero =>
      refine Eq.trans (congrArg catTrace ?_) (map_sum (⟨⟨catTrace, catTrace_zero _⟩, catTrace_add⟩ :
        (tensorList f L ⟶ tensorList f L) →+ End (𝟙_ C)) _ _)
      have h : ∑ x, lineMap L (e (orbit 0) x) = 𝟙 (tensorList f L) := by
        refine Eq.trans (Finset.sum_congr rfl fun x _ => lineMap_congr L fun j c _ => ?_)
          (sum_lineMap_single L i₀ P (List.getElem?_eq_some_iff.1 hi₀).1 fun c hc => ?_)
        · simp [e, orbit]; rfl
        · obtain rfl : b = c := Option.some_injective _ (hi₀.symm.trans hc)
          exact hsum
      rw [← Preadditive.sum_comp, h, Category.id_comp]
    | succ n ih =>
      rw [ih]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [step x _ ((σ⁻¹ ^ n) i₀) (Finset.mem_image.2 ⟨n, by simp, rfl⟩),
        show orbit (n + 1) = insert (σ⁻¹ ((σ⁻¹ ^ n) i₀)) (orbit n) by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']
          simp [orbit, Finset.range_add_one (n := n + 1)]]
  choose! k hk using hcyc
  let n := (Finset.range L.length).sup k
  have hall : ∀ i c, L[i]? = some c → i ∉ orbit n → c ≠ b := by
    rintro i c hc hi rfl
    have hlt : i < L.length := (List.getElem?_eq_some_iff.1 hc).1
    exact hi (Finset.mem_image.2 ⟨k i, by
      simpa [Nat.lt_succ_iff] using Finset.le_sup (f := k) (Finset.mem_range.2 hlt), hk i hc⟩)
  rw [main n]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hPhi : lineMap L (e (orbit n) x) =
      lineMap L (fun _ => φ x) ≫ lineMap L (fun _ => ψ x) := by
    rw [lineMap_comp]
    refine lineMap_congr L fun i c hc => ?_
    by_cases hi : i ∈ orbit n
    · simp [e, hi, P]
    · simp [e, hi, hone x c (hall i c hc hi)]
  have hψ : lineMap L (fun _ => ψ x) ≫ W = (act (g x) L v ≫
      eqToHom (congrArg (tensorList (g x)) htop)) ≫ lineMap L (fun _ => ψ x) :=
    pull fun _ => ψ x
  rw [hPhi, Category.assoc, hψ, catTrace_comp_comm, Category.assoc, lineMap_comp]
  simp only [hsplit, lineMap_id, Category.comp_id]

end Additive

variable [RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

open StateSum

/-- The trace of a closed word through the simple constituents of the colour of one label. -/
theorem closedTrace_eq_sum_update [DecidableEq α] (hJ : IsCompleteSimpleFamily k J) (f : α → C)
    {b : α} {L : List α} {v : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 + 1 < L.length)
    (h : top L v = L) {i₀ : ℕ} (hi₀ : L[i₀]? = some b)
    (hcyc : ∀ i, L[i]? = some b → ∃ n : ℕ, ((posPerm v)⁻¹ ^ n) i₀ = i) :
    closedTrace k f h =
      ∑ s, (Module.finrank k (J s ⟶ f b) : k) * closedTrace k (Function.update f b (J s)) h := by
  let κ := Σ s, Fin (Module.finrank k (J s ⟶ f b))
  let p : ∀ x : κ, f b ⟶ J x.1 := fun x =>
    qdim k (J x.1) • traceDual (Module.finBasis k (J x.1 ⟶ f b)) x.2
  let i : ∀ x : κ, J x.1 ⟶ f b := fun x => Module.finBasis k (J x.1 ⟶ f b) x.2
  have hone : ∑ x : κ, p x ≫ i x = 𝟙 (f b) := by
    simp only [p, i, Linear.smul_comp]
    rw [Fintype.sum_sigma]
    simp only [← Finset.smul_sum]
    exact hJ.sum_qdim_smul_dual_comp (f b) fun s => Module.finBasis k (J s ⟶ f b)
  have hsplit : ∀ x : κ, i x ≫ p x = 𝟙 (J x.1) := by
    intro x
    have := hJ.hasScalarEnd x.1
    simp only [i, p]
    rw [Linear.comp_smul, basis_comp_traceDual, if_pos rfl, smul_smul,
      mul_inv_cancel₀ (qdim_ne_zero_of_hasScalarEnd (k := k) _), one_smul]
  let g : κ → α → C := fun x => Function.update f b (J x.1)
  let φ : ∀ x c, f c ⟶ g x c := fun x c =>
    if hc : c = b then eqToHom (congrArg f hc) ≫ p x ≫ eqToHom (by simp [g, hc])
    else eqToHom (by simp [g, hc])
  let ψ : ∀ x c, g x c ⟶ f c := fun x c =>
    if hc : c = b then eqToHom (by simp [g, hc]) ≫ i x ≫ eqToHom (congrArg f hc.symm)
    else eqToHom (by simp [g, hc])
  have hsum : ∑ x, φ x b ≫ ψ x b = 𝟙 (f b) := by
    rw [← hone]
    exact Finset.sum_congr rfl fun x _ => by simp [φ, ψ]
  have key := congrArg (endScalar k) (catTrace_act_eq_sum g φ ψ
    (fun x c => by by_cases hc : c = b <;> simp [φ, ψ, hc, reassoc_of% hsplit x])
    (fun x c hc => by simp [φ, ψ, hc]) hsum hv h hi₀ hcyc)
  rw [endScalar_sum, Fintype.sum_sigma] at key
  refine (show closedTrace k f h = _ from key).trans (Finset.sum_congr rfl fun s _ => ?_)
  refine (Finset.sum_congr rfl fun j _ => (rfl : _ =
    closedTrace k (Function.update f b (J s)) h)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] [DecidableEq ι] in
/-- A function of the colours that is additive in each of them through the simple constituents is
the sum over the colourings by simple objects. -/
theorem eq_sum_prod_finrank_of_update : ∀ {m : ℕ} (T : (Fin m → C) → k),
    (∀ f b, T f = ∑ s, (Module.finrank k (J s ⟶ f b) : k) * T (Function.update f b (J s))) →
    ∀ f, T f = ∑ ψ : Fin m → ι,
      (∏ x, (Module.finrank k (J (ψ x) ⟶ f x) : k)) * T fun x => J (ψ x)
  | 0, T, _, f => by
    rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
    exact congrArg T (Subsingleton.elim _ _)
  | m + 1, T, hT, f => by
    rw [hT f 0, ← (Fin.consEquiv fun _ : Fin (m + 1) => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    have ih := eq_sum_prod_finrank_of_update (fun g => T (Fin.cons (J s) g))
      (fun g b => by
        rw [hT _ b.succ]
        exact Finset.sum_congr rfl fun x _ => by rw [Fin.cons_succ, Fin.cons_update])
      (Fin.tail f)
    rw [← Fin.update_cons_zero (f 0) (Fin.tail f) (J s), Fin.cons_self_tail] at ih
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, mul_assoc]
    congr 3
    funext x
    cases x using Fin.cases <;> simp

variable {m : ℕ} {L : List (Fin m)} {v : List (ℕ × Bool)}

/-- The trace of a closed word is the sum over the colourings by simple objects, weighted by the
multiplicities, when each label lies on one component. -/
theorem closedTrace_eq_sum_finrank (hJ : IsCompleteSimpleFamily k J)
    (hv : ∀ y ∈ v, y.1 + 1 < L.length) (h : top L v = L) (hmem : ∀ b, b ∈ L)
    (hcyc : ∀ i j : ℕ, ∀ b, L[i]? = some b → L[j]? = some b →
      ∃ n : ℕ, ((posPerm v)⁻¹ ^ n) i = j) (f : Fin m → C) :
    closedTrace k f h = ∑ ψ : Fin m → ι,
      (∏ x, (Module.finrank k (J (ψ x) ⟶ f x) : k)) * closedTrace k (fun x => J (ψ x)) h :=
  eq_sum_prod_finrank_of_update (fun g => closedTrace k g h) (fun g b => by
    obtain ⟨i, hi, hib⟩ := List.getElem_of_mem (hmem b)
    have hi₀ : L[i]? = some b := List.getElem?_eq_some_iff.2 ⟨hi, hib⟩
    exact closedTrace_eq_sum_update hJ g hv h hi₀ fun j hj => hcyc i j b hi₀ hj) f

/-- **Weighted colours of the same class give the same sums.** -/
theorem sum_prod_mul_closedTrace_eq (hJ : IsCompleteSimpleFamily k J)
    (hv : ∀ y ∈ v, y.1 + 1 < L.length) (h : top L v = L) (hmem : ∀ b, b ∈ L)
    (hcyc : ∀ i j : ℕ, ∀ b, L[i]? = some b → L[j]? = some b →
      ∃ n : ℕ, ((posPerm v)⁻¹ ^ n) i = j)
    {ι' : Type i'} [Fintype ι'] [DecidableEq ι'] (I : ι' → C) (w : ι' → k) (w₀ : ι → k)
    (hw : ∀ s, ∑ a, w a * (Module.finrank k (J s ⟶ I a) : k) = w₀ s) :
    ∑ a : Fin m → ι', (∏ x, w (a x)) * closedTrace k (fun x => I (a x)) h =
      ∑ ψ : Fin m → ι, (∏ x, w₀ (ψ x)) * closedTrace k (fun x => J (ψ x)) h := by
  simp only [closedTrace_eq_sum_finrank hJ hv h hmem hcyc fun x => I _, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun x a => w a * (Module.finrank k (J (ψ x) ⟶ I a) : k)]
  simp only [hw]

end Canon.BraidLine
