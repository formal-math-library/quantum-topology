/-
Tests for polynomial-time truth-table reductions.
-/
import Canon.Complexity.Oracle.Sanity
import Canon.Lemmas.Complexity.PolyTime.Cases
import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.QueryList
import Canon.Lemmas.TM2.Countable
import Canon.Published2.TruthTable

/-!
# Tests for `Published2.TruthTable`

* A truth-table reduction is a Turing reduction in the sense of
  `Complexity.PolyTimeTuringReducible`.
* Reductions compose, a problem that is reducible to one in FP is in FP, and a problem in FP is
  reducible to every problem.
* A problem is reducible to itself exactly if its values have polynomially bounded length; writing
  `2 ^ n` letters is reducible to no problem.
* The form with a condition computed from the instance, and two questions with a truth table.
* Not every decision problem is reducible to the reading of one letter.
-/

namespace Published2.TruthTable.TruthTableSanity

open Complexity

/-! ### Turing reductions -/

section Turing

variable {α₁ β₁ α₂ β₂ Γ₁ Γ₁' Γ₂ Γ₂' : Type} {enc₁ : α₁ → List Γ₁} {out₁ : β₁ → List Γ₁'}
  {f₁ : α₁ → β₁} {enc₂ : α₂ → List Γ₂} {out₂ : β₂ → List Γ₂'} {f₂ : α₂ → β₂}

/-- A code of lists tells lists apart only if the code of their members tells these apart. -/
theorem injective_of_listCode (h : Function.Injective (listCode enc₂)) : Function.Injective enc₂ :=
  fun a b hab => List.head_eq_of_cons_eq (h (a₁ := [a]) (a₂ := [b]) (by simp [listCode, hab]))

/-- A truth-table reduction is a Turing reduction: the oracle machine asks its questions one after
another. -/
theorem polyTimeTuringReducible [Finite Γ₂]
    (h : PolyTimeReducible enc₁ out₁ f₁ enc₂ out₂ f₂) :
    PolyTimeTuringReducible enc₁ out₁ f₁ enc₂ out₂ f₂ := by
  obtain ⟨Q, E, ⟨h1, h2, M, q, hM⟩, ⟨h3, -, N, r, hN⟩, ⟨p, hp⟩, hf⟩ := h
  have h4 := injective_of_listCode h2
  have hfin : Finite (Γ₁ ⊕ Option Γ₂') :=
    @Finite.of_equiv _ _ (@Finite.of_fintype _ N.tm.Γk₀Fin) N.inputAlphabet
  have : Finite Γ₁ := Finite.of_injective (Sum.inl : Γ₁ → Γ₁ ⊕ Option Γ₂') Sum.inl_injective
  have : Finite Γ₂' := Finite.of_injective (fun x => (Sum.inr (some x) : Γ₁ ⊕ Option Γ₂'))
    fun _ _ h => Option.some_injective _ (Sum.inr_injective h)
  have hl : ∀ {a : α₁} {l : List α₂}, l.map enc₂ = (Q a).map enc₂ → l = Q a :=
    fun h => List.map_injective_iff.2 h4 h
  have hw : ∀ a : α₁, (enc₁ a).map Sum.inl ++
      ((Q a).flatMap fun b => none :: (out₂ (f₂ b)).map some).map Sum.inr =
        withAnswers enc₁ out₂ (a, (Q a).map f₂) := fun a => by
    simp [withAnswers, listCode, List.flatMap_map]
  refine polyTimeTuringReducible_of_queryList_post (D := Set.range enc₁)
    (E := Set.range (withAnswers enc₁ out₂))
    (Q := Function.extend enc₁ (fun a => (Q a).map enc₂) fun _ => [])
    (Post := Function.extend (withAnswers enc₁ out₂) (fun x => out₁ (E x)) fun _ => [])
    ⟨M, q, ?_⟩ ⟨N, r, ?_⟩ p (fun a => ⟨a, rfl⟩) ?_ ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩
    beta_reduce
    rw [h1.extend_apply, List.flatMap_map]
    exact hM a
  · rintro _ ⟨x, rfl⟩
    rw [h3.extend_apply]
    exact hN x
  · intro a w hw
    rw [h1.extend_apply] at hw
    obtain ⟨b, -, hb⟩ := List.mem_map.1 hw
    exact ⟨b, hb⟩
  · intro a b hb
    rw [h1.extend_apply, List.mem_map_of_injective h4] at hb
    exact hp a b hb
  · intro a l h
    rw [h1.extend_apply] at h
    rw [hl h, hw]
    exact ⟨_, rfl⟩
  · intro a l h
    rw [h1.extend_apply] at h
    rw [hl h, hw, h3.extend_apply, hf]

/-- Non-example: the problem of writing `2 ^ n` letters on an input of `n` letters is reducible to
no problem at all. -/
theorem not_polyTimeReducible_exponential [Finite Γ₂] :
    ¬ PolyTimeReducible (fun w : List Bool => w) (fun v : List Bool => v)
      (fun w => List.replicate (2 ^ w.length) true) enc₂ out₂ f₂ := fun h =>
  not_polyTimeTuringReducible_exponential enc₂ out₂ f₂ (polyTimeTuringReducible h)

end Turing

/-! ### Coded types -/

section Coded

open PCode

variable {α₁ β₁ α₂ β₂ α₃ β₃ γ : Type} [PCode α₁] [PCode β₁] [PCode α₂] [PCode β₂] [PCode α₃]
  [PCode β₃] [PCode γ] {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {f₃ : α₃ → β₃}

/-- Between types with fixed codes, the functions in FP are those of `Complexity.PolyTime`. -/
theorem inFP_enc_iff {f : α₁ → β₁} : InFP (enc (α := α₁)) (enc (α := β₁)) f ↔ PolyTime f :=
  ⟨fun h => polyTime_iff.2 h.2.2, fun h => ⟨enc_injective, enc_injective, polyTime_iff.1 h⟩⟩

/-- The reducibility of two function problems between types with fixed codes. -/
theorem polyTimeReducible_enc_iff : PolyTimeReducible enc enc f₁ enc enc f₂ ↔
    ∃ (queries : α₁ → List α₂) (evaluate : α₁ × List β₂ → β₁),
      PolyTime queries ∧ PolyTime evaluate ∧
        (∃ p : Polynomial ℕ, ∀ a, ∀ b ∈ queries a, size (f₂ b) ≤ p.eval (size a)) ∧
          ∀ a, f₁ a = evaluate (a, (queries a).map f₂) :=
  exists₂_congr fun _ _ => and_congr inFP_enc_iff (and_congr_left fun _ => inFP_enc_iff)

/-- A problem that is reducible to one in FP is in FP. -/
theorem polyTime_of_polyTimeReducible (h : PolyTimeReducible enc enc f₁ enc enc f₂)
    (h₂ : PolyTime f₂) : PolyTime f₁ := by
  obtain ⟨Q, E, hQ, hE, -, hf⟩ := polyTimeReducible_enc_iff.1 h
  have h : PolyTime fun a => E (a, (Q a).map f₂) := by fun_prop
  exact h.congr fun a => (hf a).symm

/-- A problem in FP is reducible to every problem, without questions. -/
theorem polyTimeReducible_of_polyTime (h : PolyTime f₁) :
    PolyTimeReducible enc enc f₁ enc enc f₂ :=
  polyTimeReducible_enc_iff.2 ⟨fun _ => [], fun x => f₁ x.1, by fun_prop, by fun_prop,
    ⟨0, fun a b hb => absurd hb List.not_mem_nil⟩, fun _ => rfl⟩

/-- In particular the reading of a letter is reducible to the problem that has no instances. -/
theorem polyTimeReducible_empty : PolyTimeReducible (fun b : Bool => [b]) (fun b : Bool => [b])
    (fun b => b) (fun x : Empty => [x]) (fun b : Bool => [b]) fun x => x.elim := by
  let _ : PCode Empty := ofFintype Empty
  exact polyTimeReducible_of_polyTime polyTime_id

/-- A problem is reducible to itself exactly if its values have polynomially bounded length. -/
theorem polyTimeReducible_self_iff [Inhabited β₁] : PolyTimeReducible enc enc f₁ enc enc f₁ ↔
    ∃ p : Polynomial ℕ, ∀ a, size (f₁ a) ≤ p.eval (size a) := by
  refine ⟨fun h => (polyTimeTuringReducible h).exists_length_out_le, fun ⟨p, hp⟩ =>
    polyTimeReducible_enc_iff.2 ⟨fun a => [a], fun x => x.2.head?.getD default, by fun_prop,
      by fun_prop, ⟨p, fun a b hb => ?_⟩, fun _ => rfl⟩⟩
  rw [List.mem_singleton.1 hb]
  exact hp a

/-- Non-example: writing `2 ^ n` letters on an input of `n` letters is not reducible to itself. -/
theorem not_polyTimeReducible_self : ¬ PolyTimeReducible
    (enc (α := List Bool)) (enc (α := List Bool)) (fun w => List.replicate (2 ^ w.length) true)
    (enc (α := List Bool)) (enc (α := List Bool)) fun w => List.replicate (2 ^ w.length) true := by
  intro h
  obtain ⟨p, hp⟩ := polyTimeReducible_self_iff.1 h
  obtain ⟨n, hn⟩ := (p.comp (2 * Polynomial.X)).exists_eval_lt_two_pow
  have hs : size (List.replicate n true) = 2 * n := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, size_cons, ih, show size true = 1 from rfl]
      omega
  have h1 := (length_le_size _).trans (hp (List.replicate n true))
  rw [hs, List.length_replicate, List.length_replicate] at h1
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat] at hn
  omega

/-- Non-example: not every decision problem on binary words is reducible to the problem of reading
one letter. -/
theorem exists_not_polyTimeReducible : ∃ f : List Bool → Bool, ¬ PolyTimeReducible
    (enc (α := List Bool)) (enc (α := Bool)) f (enc (α := Bool)) (enc (α := Bool)) fun b => b := by
  classical
  by_contra h
  have h1 : ∀ f : List Bool → Bool, ∃ M : Turing.TM2ComputableAux (Letter (List Bool)) (Letter Bool),
      ∀ w, ∃ t, OutputsWithin M (enc w) (enc (f w)) t := fun f =>
    let ⟨M, p, hM⟩ := polyTime_iff.1 (polyTime_of_polyTimeReducible
      (not_not.1 fun hf => h ⟨f, hf⟩) polyTime_id)
    ⟨M, fun w => ⟨_, hM w⟩⟩
  have h2 : Countable (List Bool → Bool) := Set.countable_univ_iff.1
    ((Turing.TM2ComputableAux.countable_computed enc enc enc_injective).mono fun f _ => h1 f)
  obtain ⟨g, hg⟩ := exists_injective_nat (List Bool → Bool)
  refine Function.cantor_injective
    (fun Y : Set (List Bool) => List.replicate (g fun w => decide (w ∈ Y)) true) fun Y Y' e => ?_
  have e' := hg (by simpa using congrArg List.length e)
  ext w
  simpa using congrFun e' w

/-- In the form of Ladner, Lynch and Selman the evaluator is given a condition `c a`, which is
computed from the instance together with the questions. -/
theorem polyTimeReducible_of_condition {c : α₁ → γ} {Q : α₁ → List α₂} {E : γ × List β₂ → β₁}
    (hc : PolyTime c) (hQ : PolyTime Q) (hE : PolyTime E)
    (hp : ∃ p : Polynomial ℕ, ∀ a, ∀ b ∈ Q a, size (f₂ b) ≤ p.eval (size a))
    (hf : ∀ a, f₁ a = E (c a, (Q a).map f₂)) : PolyTimeReducible enc enc f₁ enc enc f₂ :=
  polyTimeReducible_enc_iff.2 ⟨Q, fun x => E (c x.1, x.2), hQ, by fun_prop, hp, hf⟩

/-- Two questions to a decision problem, and a truth table for the answers. -/
theorem polyTimeReducible_of_table {f₂ : α₂ → Bool} {q r : α₁ → α₂} (hq : PolyTime q)
    (hr : PolyTime r) (T : Bool → Bool → Bool) :
    PolyTimeReducible enc enc (fun a => T (f₂ (q a)) (f₂ (r a))) enc enc f₂ := by
  have hT : PolyTime fun x : Bool × Bool => T x.1 x.2 := PolyTime.of_finite _
  have hT' : PolyTime fun x : α₁ × List Bool =>
      (fun x : Bool × Bool => T x.1 x.2) (x.2.head?.getD false, x.2.tail.head?.getD false) :=
    hT.comp (by fun_prop)
  exact polyTimeReducible_enc_iff.2 ⟨fun a => [q a, r a], _, by fun_prop, hT',
    ⟨1, fun a b _ => by rw [Polynomial.eval_one]; exact le_rfl⟩, fun _ => rfl⟩

/-- One step of the composition of two reductions. The state consists of the number of answers that
have been used, in unary, and of the values of `f₂` found so far. -/
def step (Q : α₂ → List α₃) (E : α₂ × List β₃ → β₂) (l : List β₃) (s : List Unit × List β₂) (b : α₂) :
    List Unit × List β₂ :=
  (s.1 ++ List.replicate (Q b).length (), s.2 ++ [E (b, (l.drop s.1.length).take (Q b).length)])

omit [PCode β₂] [PCode α₂] [PCode α₃] [PCode β₃] in
/-- The steps find the values of `f₂` at the members of a list from the values of `f₃` at all the
questions about them. -/
theorem foldl_step {Q : α₂ → List α₃} {E : α₂ × List β₃ → β₂}
    (h : ∀ b, f₂ b = E (b, (Q b).map f₃)) (l₂ l₁ : List α₂) :
    l₂.foldl (step Q E ((l₁ ++ l₂).flatMap fun b => (Q b).map f₃))
        (List.replicate (l₁.flatMap Q).length (), l₁.map f₂) =
      (List.replicate ((l₁ ++ l₂).flatMap Q).length (), (l₁ ++ l₂).map f₂) := by
  induction l₂ generalizing l₁ with
  | nil => simp
  | cons b l₂ ih =>
    have e : step Q E ((l₁ ++ b :: l₂).flatMap fun b => (Q b).map f₃)
        (List.replicate (l₁.flatMap Q).length (), l₁.map f₂) b =
        (List.replicate ((l₁ ++ [b]).flatMap Q).length (), (l₁ ++ [b]).map f₂) := by
      have hl : (l₁.flatMap Q).length = (l₁.flatMap fun b => (Q b).map f₃).length := by
        simp [List.length_flatMap]
      unfold step
      refine Prod.ext ?_ ?_
      · simp [List.replicate_append_replicate]
      · have hb : ((Q b).map f₃ ++ l₂.flatMap fun b => (Q b).map f₃).take (Q b).length =
            (Q b).map f₃ := List.take_left' (by simp)
        simp only [List.length_replicate, List.flatMap_append, List.flatMap_cons, List.map_append]
        rw [hl, List.drop_left, hb, ← h]
        rfl
    rw [List.foldl_cons, e]
    have h' := ih (l₁ ++ [b])
    rwa [List.append_assoc, List.singleton_append] at h'

/-- Reductions compose. -/
theorem PolyTimeReducible.trans (h₁ : PolyTimeReducible enc enc f₁ enc enc f₂)
    (h₂ : PolyTimeReducible enc enc f₂ enc enc f₃) : PolyTimeReducible enc enc f₁ enc enc f₃ := by
  obtain ⟨Q, E, hQ, hE, -, hf⟩ := polyTimeReducible_enc_iff.1 h₁
  obtain ⟨Q', E', hQ', hE', ⟨p, hp⟩, hf'⟩ := polyTimeReducible_enc_iff.1 h₂
  obtain ⟨q, hq⟩ := hQ.size_le
  obtain ⟨q', hq'⟩ := hQ'.size_le
  obtain ⟨r, hr⟩ := hE'.size_le
  have hb : ∀ a, ∀ b ∈ Q a, size b ≤ q.eval (size a) := fun a b hb =>
    (size_le_of_mem hb).trans (hq a)
  have hfold : PolyTime fun x : α₁ × List β₃ => (Q x.1).foldl (step Q' E' x.2) ([], []) := by
    refine PolyTime.foldl_of_size_le_add (f := fun x : α₁ × List β₃ => step Q' E' x.2)
      (init := fun _ => ([], [])) (l := fun x => Q x.1) ?_ (polyTime_const _) (by fun_prop)
      (q'.comp q + r.comp (q + Polynomial.X) + 1) fun x s b hbx => ?_
    · have h1 : PolyTime fun y : (α₁ × List β₃) × (List Unit × List β₂) × α₂ =>
          List.replicate y.2.1.1.length () := by fun_prop
      have h2 : PolyTime fun y : (α₁ × List β₃) × (List Unit × List β₂) × α₂ =>
          List.replicate (Q' y.2.2).length () := by fun_prop
      have h3 : PolyTime fun y : (α₁ × List β₃) × (List Unit × List β₂) × α₂ =>
          (y.1.2.drop y.2.1.1.length).take (Q' y.2.2).length :=
        PolyTime.take h2 (PolyTime.drop h1 (by fun_prop))
      unfold step
      fun_prop
    · have h1 : size x = size x.1 + size x.2 := size_prod x
      have h2 : size b ≤ q.eval (size x) := (hb x.1 b hbx).trans (q.eval_mono_nat (by omega))
      have h3 : size ((x.2.drop s.1.length).take (Q' b).length) ≤ size x :=
        ((size_take_le _ _).trans (size_drop_le x.2 s.1.length)).trans (by omega)
      have h4 : (Q' b).length ≤ (q'.comp q).eval (size x) :=
        ((length_le_size (Q' b)).trans (hq' b)).trans (q'.eval_le_eval_comp_nat q h2)
      have h5 : size (E' (b, (x.2.drop s.1.length).take (Q' b).length)) ≤
          (r.comp (q + Polynomial.X)).eval (size x) := by
        refine (hr _).trans (r.eval_le_eval_comp_nat (q + Polynomial.X) ?_)
        rw [size_prod, Polynomial.eval_add, Polynomial.eval_X]
        exact add_le_add h2 h3
      unfold step
      rw [size_prod, size_prod s, size_append, size_replicate_unit, size_append, size_cons, size_nil]
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
  refine polyTimeReducible_enc_iff.2 ⟨fun a => (Q a).flatMap Q',
    fun x => E (x.1, ((Q x.1).foldl (step Q' E' x.2) ([], [])).2), by fun_prop, by fun_prop,
    ⟨p.comp q, fun a b' hb' => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb1, hb2⟩ := List.mem_flatMap.1 hb'
    exact (hp b b' hb2).trans (Polynomial.eval_le_eval_comp_nat p q (hb a b hb1))
  · have h := foldl_step hf' (Q a) []
    simp only [List.nil_append, List.flatMap_nil, List.length_nil, List.replicate_zero,
      List.map_nil] at h
    simp only [List.map_flatMap]
    rw [h]
    exact hf a

end Coded

end Published2.TruthTable.TruthTableSanity
