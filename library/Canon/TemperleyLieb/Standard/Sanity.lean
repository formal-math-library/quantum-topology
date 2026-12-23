import Canon.TemperleyLieb.Standard
import Canon.Lemmas.TemperleyLieb.LinkState
import Canon.Lemmas.TemperleyLieb.TLBasic
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Tests for the standard modules of the Temperley–Lieb algebras

Monic diagrams are counted in small cases and are stable under juxtaposition; the submodule
that is divided out is the span of the diagrams that are not monic; the classes of the monic
diagrams form a basis of the standard module, which is not zero for `2 * p ≤ n`; the generators
act by zero on the one-dimensional module without arcs, by the loop value on the class of the
cup, and move the arc of a link state on three points. The rank of the standard module over the
ground ring is the number of monic diagrams, a difference of two binomial coefficients: it is
`1` without arcs, `n - 1` with one arc, and `5` and `9` with two arcs on five and on six points.
-/

namespace TemperleyLiebB.StandardSanity

open CategoryTheory

universe u

/-! ### Monic diagrams -/

/-- The identity diagram is monic. -/
theorem isMonic_id (n : ℕ) : (Diagram.id n).IsMonic :=
  fun i => ⟨i, rfl⟩

/-- The generator diagram on two strands is not monic: its two bottom points are joined. -/
theorem not_isMonic_cupCap : ¬ (Diagram.cupCap 0 (Nat.lt_succ_self 1)).IsMonic := by
  decide

/-- The only monic diagram on two strands is the identity. -/
theorem card_isMonic_two_two : Fintype.card {d : Diagram 2 2 // d.IsMonic} = 1 := by
  decide

/-- Without bottom points every diagram is monic: one diagram with two top points. -/
theorem card_isMonic_zero_two : Fintype.card {d : Diagram 0 2 // d.IsMonic} = 1 := by
  decide

/-- There are two link states on three points with one arc. -/
theorem card_isMonic_one_three : Fintype.card {d : Diagram 1 3 // d.IsMonic} = 2 := by
  decide

/-- There are two link states on four points with two arcs. -/
theorem card_isMonic_zero_four : Fintype.card {d : Diagram 0 4 // d.IsMonic} = 2 := by
  decide

/-- No diagram with three bottom points and one top point is monic. -/
theorem card_isMonic_three_one : Fintype.card {d : Diagram 3 1 // d.IsMonic} = 0 := by
  decide

/-- A diagram is monic exactly when no arc joins two of its bottom points. -/
theorem isMonic_iff {m n : ℕ} (d : Diagram m n) :
    d.IsMonic ↔ ∀ a a' : Fin m, d.1 (Sum.inl a) ≠ Sum.inl a' := by
  unfold Diagram.IsMonic
  constructor
  · intro h a a' ha
    obtain ⟨j, hj⟩ := h a
    rw [ha] at hj
    exact Sum.inl_ne_inr hj
  · intro h i
    rcases hi : d.1 (Sum.inl i) with a | j
    · exact (h i a hi).elim
    · exact ⟨j, rfl⟩

/-- Stacking a diagram on top of a diagram that is not monic gives a diagram that is not monic:
an arc between two bottom points stays. -/
theorem not_isMonic_comp {l m p : ℕ} {a : Diagram l m} (h : ¬ a.IsMonic) (b : Diagram m p) :
    ¬ (a.comp b).IsMonic := by
  rw [isMonic_iff] at h ⊢
  intro hc
  apply h
  intro x x' hx
  exact hc x x' (stack_inl_of_inl a.1 b.1 hx)

/-! ### The submodule that is divided out -/

section

variable {k : Type u} [CommRing k] {δ : k} {l m n p : ℕ}

/-- Composing a combination of diagrams that are not monic with anything stacked on top gives a
combination of diagrams that are not monic. -/
theorem compose_mem_supported {x : Diagram l m →₀ k}
    (hx : x ∈ Finsupp.supported k k {d : Diagram l m | ¬ d.IsMonic}) (y : Diagram m p →₀ k) :
    compose δ x y ∈ Finsupp.supported k k {d : Diagram l p | ¬ d.IsMonic} := by
  rw [Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    induction y using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add y₁ y₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | single e s =>
      rw [compose_single_single]
      exact Finsupp.single_mem_supported k _ (not_isMonic_comp hd e)
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add x₁ x₂ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
  | smul c x _ h => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h

/-- The submodule `capSubmodule`, generated under stacking on top by the diagrams that are not
monic, is their linear span: it consists of the combinations of diagrams that are not monic. -/
theorem mem_capSubmodule_iff (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    x ∈ capSubmodule k δ m n ↔ x ∈ Finsupp.supported k k {d : Diagram m n | ¬ d.IsMonic} := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      exact Finsupp.single_mem_supported k _ hd
    | zero => exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a x _ h => exact compose_mem_supported h a
  · intro hx
    rw [Finsupp.supported_eq_span_single] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := hx
      exact Submodule.subset_span ⟨d, hd, rfl⟩
    | zero => exact zero_mem _
    | add x₁ x₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul c x _ h =>
      have e : (show End (TLCat.obj k δ n) from c • 𝟙 _) • x = c • x := by
        rw [End.smul_right, Linear.comp_smul, Category.comp_id]
      exact e ▸ Submodule.smul_mem _ _ h

end

/-! ### The standard modules -/

section

variable {k : Type u} [CommRing k] {δ : k} {m n p : ℕ}

/-- A diagram with coefficient one lies in the span of a set of diagrams exactly when it belongs
to the set. -/
theorem single_mem_supported_iff [Nontrivial k] (s : Set (Diagram m n)) (d : Diagram m n) :
    Finsupp.single d (1 : k) ∈ Finsupp.supported k k s ↔ d ∈ s := by
  classical
  rw [Finsupp.mem_supported, Finsupp.support_single d one_ne_zero,
    Finset.coe_singleton, Set.singleton_subset_iff]

/-- The part of a combination of diagrams carried by the monic diagrams differs from it by a
combination of diagrams that are not monic. -/
theorem filter_sub_mem_supported (y : Diagram m n →₀ k) :
    Finsupp.filter (fun d => d.IsMonic) y - y ∈
      Finsupp.supported k k {d : Diagram m n | ¬ d.IsMonic} := by
  intro d hd
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hd
  intro hm
  apply hd
  rw [Finsupp.sub_apply, Finsupp.filter_apply_pos _ _ hm, sub_self]

/-- A combination of monic diagrams that is also a combination of diagrams that are not monic
is zero. -/
theorem eq_zero_of_mem_supported {x : Diagram m n →₀ k}
    (h1 : x ∈ Finsupp.supported k k {d : Diagram m n | d.IsMonic})
    (h2 : x ∈ Finsupp.supported k k {d : Diagram m n | ¬ d.IsMonic}) : x = 0 := by
  refine Finsupp.ext fun d => ?_
  by_contra h
  exact h2 (Finsupp.mem_support_iff.2 h) (h1 (Finsupp.mem_support_iff.2 h))

/-- The class of a combination of diagrams vanishes in the standard module exactly when all its
diagrams fail to be monic. -/
theorem mk_eq_zero_iff (x : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n) :
    (StandardModule.mk x : StandardModule k δ n p) = 0 ↔
      x ∈ Finsupp.supported k k {d : Diagram (n - 2 * p) n | ¬ d.IsMonic} :=
  (Submodule.Quotient.mk_eq_zero _).trans (mem_capSubmodule_iff x)

/-- The algebra acts on classes by stacking on top. -/
theorem smul_mk (a : TL k δ n) (x : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n) :
    a • (StandardModule.mk x : StandardModule k δ n p) = StandardModule.mk (compose δ x a) :=
  rfl

/-- Every element of the standard module is the class of a combination of diagrams. -/
theorem mk_surjective (v : StandardModule k δ n p) :
    ∃ x : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n, StandardModule.mk x = v :=
  Submodule.Quotient.mk_surjective _ v

/-- Two combinations of diagrams have the same class exactly when they differ by a combination
of diagrams that are not monic. -/
theorem mk_eq_mk_iff (x y : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n) :
    (StandardModule.mk x : StandardModule k δ n p) = StandardModule.mk y ↔
      x - y ∈ Finsupp.supported k k {d : Diagram (n - 2 * p) n | ¬ d.IsMonic} :=
  (Submodule.Quotient.eq _).trans (mem_capSubmodule_iff _)

end

/-- The class of a diagram vanishes in the standard module exactly when the diagram is not
monic. -/
theorem mk_single_eq_zero_iff {k : Type u} [CommRing k] {δ : k} {n p : ℕ} [Nontrivial k]
    (d : Diagram (n - 2 * p) n) :
    (StandardModule.mk (Finsupp.single d 1) : StandardModule k δ n p) = 0 ↔ ¬ d.IsMonic :=
  (mk_eq_zero_iff _).trans (single_mem_supported_iff {d : Diagram (n - 2 * p) n | ¬ d.IsMonic} d)

/-- The classes of the monic diagrams form a basis of the standard module: every element is the
class of exactly one combination of monic diagrams. -/
theorem existsUnique_monic {k : Type u} [CommRing k] {δ : k} {n p : ℕ}
    (v : StandardModule k δ n p) :
    ∃! x : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n,
      x ∈ Finsupp.supported k k {d : Diagram (n - 2 * p) n | d.IsMonic} ∧
        StandardModule.mk x = v := by
  classical
  obtain ⟨y, rfl⟩ := mk_surjective v
  let y' : Diagram (n - 2 * p) n →₀ k := y
  let z : Diagram (n - 2 * p) n →₀ k := Finsupp.filter (fun d => d.IsMonic) y'
  have hf : z ∈ Finsupp.supported k k {d : Diagram (n - 2 * p) n | d.IsMonic} := by
    intro d hd
    by_contra hm
    exact Finsupp.mem_support_iff.1 hd (Finsupp.filter_apply_neg _ _ hm)
  have h2 : z - y' ∈ Finsupp.supported k k {d : Diagram (n - 2 * p) n | ¬ d.IsMonic} :=
    filter_sub_mem_supported y'
  refine ⟨z, ⟨hf, (mk_eq_mk_iff _ _).2 h2⟩, ?_⟩
  rintro x ⟨hx, hxy⟩
  let x' : Diagram (n - 2 * p) n →₀ k := x
  have h1 : x' - y' ∈ Finsupp.supported k k {d : Diagram (n - 2 * p) n | ¬ d.IsMonic} :=
    (mk_eq_mk_iff _ _).1 hxy
  have h3 : x' - z = 0 := by
    refine eq_zero_of_mem_supported (sub_mem hx hf) ?_
    have := sub_mem h1 h2
    rwa [sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 h3

/-! ### Existence of link states -/

/-- The cup: no bottom point, two top points joined. The only link state on two points with one
arc. -/
def cup : Diagram 0 2 :=
  ⟨Sum.map (fun x => x) Fin.rev, by decide⟩

/-- Two monic diagrams placed side by side form a monic diagram. -/
theorem isMonic_tensor {m n m' n' : ℕ} {a : Diagram m n} {b : Diagram m' n'} (ha : a.IsMonic)
    (hb : b.IsMonic) : (a.tensor b).IsMonic := by
  intro i
  obtain ⟨w, rfl⟩ := (finSumFinEquiv (m := m) (n := m')).surjective i
  rcases w with i₁ | i₂
  · obtain ⟨j, hj⟩ := ha i₁
    refine ⟨finSumFinEquiv (Sum.inl j), ?_⟩
    have h := tensorPartner_apply a.1 b.1 (Sum.inl (Sum.inl i₁))
    rw [Sum.map_inl, hj] at h
    exact h
  · obtain ⟨j, hj⟩ := hb i₂
    refine ⟨finSumFinEquiv (Sum.inr j), ?_⟩
    have h := tensorPartner_apply a.1 b.1 (Sum.inr (Sum.inl i₂))
    rw [Sum.map_inr, hj] at h
    exact h

/-- There is a link state with `t` defects and `p` arcs: the identity on `t` strands with `p`
cups to its right. -/
theorem exists_isMonic (p t n : ℕ) (h : t + 2 * p = n) : ∃ d : Diagram t n, d.IsMonic := by
  subst h
  induction p with
  | zero => exact ⟨Diagram.id t, isMonic_id t⟩
  | succ p ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d.tensor cup, isMonic_tensor hd (fun i => i.elim0)⟩

/-- Over a nonzero ring the standard module with `p` arcs on `n` strands is not zero as long as
`2 * p ≤ n`. -/
theorem nontrivial_standardModule {k : Type u} [CommRing k] {δ : k} {n p : ℕ} [Nontrivial k]
    (h : 2 * p ≤ n) : Nontrivial (StandardModule k δ n p) := by
  obtain ⟨d, hd⟩ := exists_isMonic p (n - 2 * p) n (by omega)
  exact ⟨⟨StandardModule.mk (Finsupp.single d 1), 0,
    fun h0 => (mk_single_eq_zero_iff d).1 h0 hd⟩⟩

/-- Beyond the range `2 * p ≤ n` of the sources the standard module does not depend on `p`: it is
the module of the diagrams without bottom points, which is the standard module with `2 * p = n`
when `n` is even. -/
theorem standardModule_eq_of_le (k : Type u) [CommRing k] (δ : k) {n p p' : ℕ} (h : n ≤ 2 * p)
    (h' : n ≤ 2 * p') : StandardModule k δ n p = StandardModule k δ n p' := by
  unfold StandardModule
  rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le h']

/-! ### The module without arcs -/

section

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- A generator diagram stacked on top of any diagram on `n` strands gives a diagram that is not
monic. -/
theorem not_isMonic_comp_cupCap (d : Diagram n n) (i : ℕ) (hi : i + 1 < n) :
    ¬ (d.comp (Diagram.cupCap i hi)).IsMonic := by
  intro hm
  have h1 := stack_inr_of_inr d.1 (Diagram.cupCap i hi).1 (cupCapPartner_inr_left i hi)
  have h2 : (d.comp (Diagram.cupCap i hi)).1 = idPartner n :=
    (d.comp (Diagram.cupCap i hi)).2.eq_idPartner ((isMonic_iff _).1 hm)
  have h3 : (d.comp (Diagram.cupCap i hi)).1 (Sum.inr ⟨i, Nat.lt_of_succ_lt hi⟩) =
      Sum.inr ⟨i + 1, hi⟩ := h1
  rw [h2] at h3
  exact Sum.inl_ne_inr h3

/-- Every generator acts by zero on the standard module without arcs. -/
theorem gen_smul_eq_zero (i : ℕ) (hi : i + 1 < n) (v : StandardModule k δ n 0) :
    TL.gen k δ i hi • v = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective v
  refine (mk_eq_zero_iff _).2 ?_
  have hg : (show Diagram n n →₀ k from TL.gen k δ i hi) =
      Finsupp.single (Diagram.cupCap i hi) 1 := TL.basis_apply _
  let x' : Diagram n n →₀ k := x
  change compose δ x' (show Diagram n n →₀ k from TL.gen k δ i hi) ∈
    Finsupp.supported k k {d : Diagram n n | ¬ d.IsMonic}
  rw [hg]
  induction x' using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add y₁ y₂ h₁ h₂ => rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
  | single d r =>
    rw [compose_single_single]
    exact Finsupp.single_mem_supported k _ (not_isMonic_comp_cupCap d i hi)

/-- The standard module without arcs is spanned by the class of the identity diagram: every
element is the class of a multiple of the identity diagram. -/
theorem exists_eq_mk_id (v : StandardModule k δ n 0) :
    ∃ c : k, v = StandardModule.mk (Finsupp.single (Diagram.id n) c) := by
  classical
  obtain ⟨x, ⟨hx, rfl⟩, -⟩ := existsUnique_monic v
  let x' : Diagram n n →₀ k := x
  refine ⟨x' (Diagram.id n), ?_⟩
  have h : x' = Finsupp.single (Diagram.id n) (x' (Diagram.id n)) := by
    refine Finsupp.ext fun d => ?_
    by_cases hd : d = Diagram.id n
    · rw [hd, Finsupp.single_eq_same]
    · rw [Finsupp.single_apply, if_neg (Ne.symm hd)]
      by_contra h0
      have hm : d.IsMonic := hx (Finsupp.mem_support_iff.2 h0)
      exact hd (Subtype.ext (d.2.eq_idPartner ((isMonic_iff d).1 hm)))
  exact congrArg StandardModule.mk h

/-- The standard module without arcs is free of rank one on the class of the identity diagram,
the link state without links: every element is a unique multiple of that class. -/
theorem existsUnique_mk_id (v : StandardModule k δ n 0) :
    ∃! c : k, v = StandardModule.mk (Finsupp.single (Diagram.id n) c) := by
  classical
  obtain ⟨c, hc⟩ := exists_eq_mk_id v
  refine ⟨c, hc, fun c' hc' => ?_⟩
  have h := (mk_eq_mk_iff (n := n) (p := 0) _ _).1 (hc'.symm.trans hc)
  by_contra hne
  have h1 : Diagram.id n ∈ (Finsupp.single (Diagram.id n) c' -
      Finsupp.single (Diagram.id n) c : Diagram n n →₀ k).support := by
    rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact sub_ne_zero.2 hne
  exact h h1 (isMonic_id n)

end

/-! ### The action on link states -/

/-- The pairing of the link state on three points whose arc joins the first two points. -/
def arcLeftPartner : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3
  | Sum.inl _ => Sum.inr 2
  | Sum.inr 0 => Sum.inr 1
  | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inl 0

/-- The link state on three points whose arc joins the first two points. -/
def arcLeft : Diagram 1 3 :=
  ⟨arcLeftPartner, by decide⟩

/-- The pairing of the link state on three points whose arc joins the last two points. -/
def arcRightPartner : Fin 1 ⊕ Fin 3 → Fin 1 ⊕ Fin 3
  | Sum.inl _ => Sum.inr 0
  | Sum.inr 0 => Sum.inl 0
  | Sum.inr 1 => Sum.inr 2
  | Sum.inr 2 => Sum.inr 1

/-- The link state on three points whose arc joins the last two points. -/
def arcRight : Diagram 1 3 :=
  ⟨arcRightPartner, by decide⟩

/-- The pairing of the link state on four points whose arc joins the first two points. -/
def arcFirstPartner : Fin 2 ⊕ Fin 4 → Fin 2 ⊕ Fin 4
  | Sum.inl 0 => Sum.inr 2
  | Sum.inl 1 => Sum.inr 3
  | Sum.inr 0 => Sum.inr 1
  | Sum.inr 1 => Sum.inr 0
  | Sum.inr 2 => Sum.inl 0
  | Sum.inr 3 => Sum.inl 1

/-- The link state on four points with one arc, joining the first two points. -/
def arcFirst : Diagram 2 4 :=
  ⟨arcFirstPartner, by decide⟩

section

variable {k : Type u} [CommRing k] {δ : k} {n p : ℕ}

/-- A generator acts on the class of a diagram by stacking its diagram on top; each closed loop
gives a factor `δ`. -/
theorem gen_smul_mk_single (i : ℕ) (hi : i + 1 < n) (d : Diagram (n - 2 * p) n) (r : k) :
    TL.gen k δ i hi • (StandardModule.mk (Finsupp.single d r) : StandardModule k δ n p) =
      StandardModule.mk (Finsupp.single (d.comp (Diagram.cupCap i hi))
        (r * δ ^ d.loops (Diagram.cupCap i hi))) := by
  have hg : (show Diagram n n →₀ k from TL.gen k δ i hi) =
      Finsupp.single (Diagram.cupCap i hi) 1 := TL.basis_apply _
  have h : compose δ (Finsupp.single d r) (show Diagram n n →₀ k from TL.gen k δ i hi) =
      Finsupp.single (d.comp (Diagram.cupCap i hi)) (r * δ ^ d.loops (Diagram.cupCap i hi)) := by
    rw [hg, compose_single_single, mul_one]
  exact congrArg StandardModule.mk h

/-- The action of a generator on the class of a diagram, once the stacked diagram and its number
of loops are known. -/
theorem gen_smul_mk_single_eq (i : ℕ) (hi : i + 1 < n) (d d' : Diagram (n - 2 * p) n) (l : ℕ)
    (h1 : d.comp (Diagram.cupCap i hi) = d') (h2 : d.loops (Diagram.cupCap i hi) = l) :
    TL.gen k δ i hi • (StandardModule.mk (Finsupp.single d 1) : StandardModule k δ n p) =
      StandardModule.mk (Finsupp.single d' (δ ^ l)) := by
  subst h1 h2
  have h := gen_smul_mk_single (k := k) (δ := δ) (p := p) i hi d 1
  rw [one_mul] at h
  exact h

/-- On the class of the cup the generator on two strands acts by the loop value. -/
theorem gen_smul_mk_cup :
    TL.gen k δ 0 (Nat.lt_succ_self 1) •
        (StandardModule.mk (Finsupp.single cup 1) : StandardModule k δ 2 1) =
      StandardModule.mk (Finsupp.single cup (δ ^ 1)) :=
  gen_smul_mk_single_eq (n := 2) (p := 1) 0 (Nat.lt_succ_self 1) cup cup 1 (by decide) (by decide)

/-- On three points, the first generator multiplies the link state with the arc on the left by
the loop value. -/
theorem gen_zero_smul_mk_arcLeft :
    TL.gen k δ 0 (Nat.lt_of_sub_eq_succ rfl : 0 + 1 < 3) •
        (StandardModule.mk (Finsupp.single arcLeft 1) : StandardModule k δ 3 1) =
      StandardModule.mk (Finsupp.single arcLeft (δ ^ 1)) :=
  gen_smul_mk_single_eq (n := 3) (p := 1) 0 _ arcLeft arcLeft 1 (by decide) (by decide)

/-- On three points, the second generator moves the arc of a link state from the left to the
right, without a loop. -/
theorem gen_one_smul_mk_arcLeft :
    TL.gen k δ 1 (Nat.lt_succ_self 2) •
        (StandardModule.mk (Finsupp.single arcLeft 1) : StandardModule k δ 3 1) =
      StandardModule.mk (Finsupp.single arcRight (δ ^ 0)) :=
  gen_smul_mk_single_eq (n := 3) (p := 1) 1 (Nat.lt_succ_self 2) arcLeft arcRight 0 (by decide)
    (by decide)

/-- On four points, a generator that joins the two unpaired points of a link state kills it. -/
theorem gen_two_smul_mk_arcFirst :
    TL.gen k δ 2 (Nat.lt_succ_self 3) •
        (StandardModule.mk (Finsupp.single arcFirst 1) : StandardModule k δ 4 1) = 0 := by
  have h1 : ¬ (arcFirst.comp (Diagram.cupCap 2 (Nat.lt_succ_self 3))).IsMonic := by decide
  rw [gen_smul_mk_single (k := k) (δ := δ) (n := 4) (p := 1) 2 (Nat.lt_succ_self 3) arcFirst 1]
  exact (mk_eq_zero_iff _).2 (Finsupp.single_mem_supported k _ h1)

end

/-- The standard module with one arc on three strands is free of rank two: every element is a
unique combination of the classes of the two link states. -/
theorem existsUnique_mk_arcLeft_arcRight {k : Type u} [CommRing k] {δ : k}
    (v : StandardModule k δ 3 1) :
    ∃! c : k × k,
      v = StandardModule.mk (Finsupp.single arcLeft c.1 + Finsupp.single arcRight c.2) := by
  classical
  have hne : arcLeft ≠ arcRight := by decide
  have hall : ∀ d : Diagram 1 3, d.IsMonic → d = arcLeft ∨ d = arcRight := by decide
  have hmon : ∀ a b : k, (Finsupp.single arcLeft a + Finsupp.single arcRight b : Diagram 1 3 →₀ k) ∈
      Finsupp.supported k k {d : Diagram 1 3 | d.IsMonic} := fun a b =>
    add_mem (Finsupp.single_mem_supported k _ (by decide))
      (Finsupp.single_mem_supported k _ (by decide))
  obtain ⟨x, ⟨hx, rfl⟩, huniq⟩ := existsUnique_monic v
  let x' : Diagram 1 3 →₀ k := x
  have hx' : x' = Finsupp.single arcLeft (x' arcLeft) + Finsupp.single arcRight (x' arcRight) := by
    refine Finsupp.ext fun d => ?_
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : arcLeft = d
    · rw [if_pos h1, if_neg (fun h2 => hne (h1.trans h2.symm)), add_zero, h1]
    · by_cases h2 : arcRight = d
      · rw [if_neg h1, if_pos h2, zero_add, h2]
      · rw [if_neg h1, if_neg h2, add_zero]
        by_contra h0
        rcases hall d (hx (Finsupp.mem_support_iff.2 h0)) with h | h
        · exact h1 h.symm
        · exact h2 h.symm
  refine ⟨(x' arcLeft, x' arcRight), congrArg StandardModule.mk hx', ?_⟩
  rintro ⟨a, b⟩ hab
  have h3 : (Finsupp.single arcLeft a + Finsupp.single arcRight b : Diagram 1 3 →₀ k) = x' :=
    huniq _ ⟨hmon a b, hab.symm⟩
  have ha : a = x' arcLeft := by
    rw [← h3, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne, add_zero]
  have hb : b = x' arcRight := by
    rw [← h3, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne.symm, zero_add]
  rw [ha, hb]

/-- For a nonzero loop value over a field, the two standard modules on two strands are not
isomorphic: the generator acts by the loop value on one and by zero on the other. -/
theorem isEmpty_linearEquiv_two {K : Type u} [Field K] {δ : K} (hδ : δ ≠ 0) :
    IsEmpty (StandardModule K δ 2 1 ≃ₗ[TL K δ 2] StandardModule K δ 2 0) := by
  classical
  refine ⟨fun E => ?_⟩
  let v : StandardModule K δ 2 1 := StandardModule.mk (Finsupp.single cup 1)
  have h0 : TL.gen K δ 0 (Nat.lt_succ_self 1) • v =
      StandardModule.mk (Finsupp.single cup (δ ^ 1)) := gen_smul_mk_cup
  have h1 : E (TL.gen K δ 0 (Nat.lt_succ_self 1) • v) = 0 :=
    (E.map_smul _ v).trans (gen_smul_eq_zero _ _ _)
  rw [h0, pow_one] at h1
  have h2 : (StandardModule.mk (Finsupp.single cup δ) : StandardModule K δ 2 1) = 0 :=
    E.injective (h1.trans (map_zero E).symm)
  have h3 := (mk_eq_zero_iff (n := 2) (p := 1) _).1 h2
  have h4 : cup ∈ (Finsupp.single cup δ).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact hδ
  exact h3 h4 (fun i => i.elim0)

/-! ### Dimensions -/

section

variable {k : Type u} [CommRing k] {δ : k} {n p : ℕ}

/-- A scalar of the ground ring acts on the standard module, through the algebra, by multiplying
the coefficients of the diagrams. -/
theorem algebraMap_smul_mk (c : k) (x : TLCat.obj k δ (n - 2 * p) ⟶ TLCat.obj k δ n) :
    algebraMap k (TL k δ n) c • (StandardModule.mk x : StandardModule k δ n p) =
      StandardModule.mk (c • x) := by
  have e : (show End (TLCat.obj k δ n) from c • 𝟙 _) • x = c • x := by
    rw [End.smul_right, Linear.comp_smul, Category.comp_id]
  exact congrArg StandardModule.mk e

/-- The classes of the monic diagrams form a basis of the standard module over the ground
ring. -/
theorem exists_basis_mk_single (k : Type u) [CommRing k] (δ : k) (n p : ℕ) :
    ∃ b : Module.Basis {d : Diagram (n - 2 * p) n // d.IsMonic} k
        (RestrictScalars k (TL k δ n) (StandardModule k δ n p)),
      ∀ d, b d = (StandardModule.mk (Finsupp.single d.1 1) : StandardModule k δ n p) := by
  classical
  let f : Finsupp.supported k k {d : Diagram (n - 2 * p) n | d.IsMonic} →ₗ[k]
      RestrictScalars k (TL k δ n) (StandardModule k δ n p) :=
    { toFun := fun x => (StandardModule.mk (x : Diagram (n - 2 * p) n →₀ k) :
        StandardModule k δ n p)
      map_add' := fun x y => rfl
      map_smul' := fun c x => (algebraMap_smul_mk c _).symm }
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨z, -, hz⟩ := existsUnique_monic (f x)
      exact Subtype.ext ((hz _ ⟨x.2, rfl⟩).trans (hz _ ⟨y.2, hxy.symm⟩).symm)
    · intro v
      obtain ⟨x, ⟨hx, rfl⟩, -⟩ := existsUnique_monic (k := k) (δ := δ) (n := n) (p := p) v
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨Module.Basis.ofRepr ((LinearEquiv.ofBijective f hf).symm ≪≫ₗ
    Finsupp.supportedEquivFinsupp {d : Diagram (n - 2 * p) n | d.IsMonic}), fun d => ?_⟩
  exact congrArg
    (fun y : Diagram (n - 2 * p) n →₀ k => (StandardModule.mk y : StandardModule k δ n p))
    (Finsupp.supportedEquivFinsupp_symm_single {d : Diagram (n - 2 * p) n | d.IsMonic} d 1)

/-- The rank of the standard module over the ground ring is the number of monic diagrams with
`n - 2 * p` bottom points and `n` top points, the link states on `n` points with `p` arcs. -/
theorem finrank_standardModule [Nontrivial k] (δ : k) (n p : ℕ) :
    Module.finrank k (RestrictScalars k (TL k δ n) (StandardModule k δ n p)) =
      Fintype.card {d : Diagram (n - 2 * p) n // d.IsMonic} := by
  obtain ⟨b, -⟩ := exists_basis_mk_single k δ n p
  exact Module.finrank_eq_card_basis b

end

/-- The ballot count of the monic diagrams with `t` bottom points and `n = t + 2 * p` top points,
the link states on `n` points with `p` arcs: their number, added to the binomial coefficient
`n.choose (p - 1)` when `p` is positive, is the binomial coefficient `n.choose p`. -/
theorem card_isMonic_add_choose (n : ℕ) : ∀ t p : ℕ, t + 2 * p = n →
    Fintype.card {d : Diagram t n // d.IsMonic} + (if p = 0 then 0 else n.choose (p - 1)) =
      n.choose p := by
  suffices H : ∀ t p : ℕ, t + 2 * p = n →
      Fintype.card (MonicDiagram t n) + (if p = 0 then 0 else n.choose (p - 1)) = n.choose p from H
  induction n with
  | zero =>
    intro t p h
    obtain rfl : t = 0 := by omega
    obtain rfl : p = 0 := by omega
    rw [MonicDiagram.card_self, if_pos rfl, Nat.choose_zero_right]
  | succ n ih =>
    intro t p h
    cases t with
    | zero =>
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      obtain rfl : n = 2 * q + 1 := by omega
      have h1 := ih 1 q (by omega)
      have e1 := Nat.choose_succ_succ' (2 * q + 1) q
      have e2 := Nat.choose_symm_half q
      rw [MonicDiagram.card_zero_succ, if_neg (Nat.succ_ne_zero q), Nat.add_sub_cancel]
      cases q with
      | zero =>
        rw [if_pos rfl] at h1
        rw [Nat.choose_zero_right] at h1 e1 e2 ⊢
        omega
      | succ r =>
        rw [if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel] at h1
        have e3 := Nat.choose_succ_succ' (2 * (r + 1) + 1) r
        omega
    | succ s =>
      rw [MonicDiagram.card_succ_succ]
      cases p with
      | zero =>
        obtain rfl : s = n := by omega
        rw [MonicDiagram.card_self, MonicDiagram.card_of_lt (by omega), if_pos rfl,
          Nat.choose_zero_right]
      | succ q =>
        have h1 := ih s (q + 1) (by omega)
        have h2 := ih (s + 2) q (by omega)
        have e1 := Nat.choose_succ_succ' n q
        rw [if_neg (Nat.succ_ne_zero q), Nat.add_sub_cancel] at h1 ⊢
        cases q with
        | zero =>
          rw [if_pos rfl] at h2
          rw [Nat.choose_zero_right] at h1 h2 e1 ⊢
          omega
        | succ r =>
          rw [if_neg (Nat.succ_ne_zero r), Nat.add_sub_cancel] at h2
          have e3 := Nat.choose_succ_succ' n r
          omega

section

variable {k : Type u} [CommRing k] [Nontrivial k]

/-- The standard module without arcs has rank one, whatever the number of strands. -/
theorem finrank_standardModule_zero (δ : k) (n : ℕ) :
    Module.finrank k (RestrictScalars k (TL k δ n) (StandardModule k δ n 0)) = 1 := by
  have h := card_isMonic_add_choose n (n - 2 * 0) 0 (by omega)
  rw [if_pos rfl, add_zero, Nat.choose_zero_right] at h
  rw [finrank_standardModule, h]

/-- The rank of the standard module with `p + 1` arcs on `n` strands, for `2 * (p + 1) ≤ n`: added
to the binomial coefficient `n.choose p` it gives the binomial coefficient `n.choose (p + 1)`. -/
theorem finrank_standardModule_succ_add_choose (δ : k) {n p : ℕ} (hp : 2 * (p + 1) ≤ n) :
    Module.finrank k (RestrictScalars k (TL k δ n) (StandardModule k δ n (p + 1))) + n.choose p =
      n.choose (p + 1) := by
  have h := card_isMonic_add_choose n (n - 2 * (p + 1)) (p + 1) (by omega)
  rw [if_neg (Nat.succ_ne_zero p), Nat.add_sub_cancel] at h
  rw [finrank_standardModule, h]

/-- The standard module with one arc on `n` strands, for `2 ≤ n`, has rank `n - 1`. -/
theorem finrank_standardModule_one (δ : k) {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank k (RestrictScalars k (TL k δ n) (StandardModule k δ n 1)) + 1 = n := by
  have h : Module.finrank k (RestrictScalars k (TL k δ n) (StandardModule k δ n 1)) +
      n.choose 0 = n.choose 1 := finrank_standardModule_succ_add_choose δ (p := 0) (by omega)
  rwa [Nat.choose_zero_right, Nat.choose_one_right] at h

/-- The standard module with two arcs on five strands has rank five. -/
theorem finrank_standardModule_five_two (δ : k) :
    Module.finrank k (RestrictScalars k (TL k δ 5) (StandardModule k δ 5 2)) = 5 := by
  have h : Module.finrank k (RestrictScalars k (TL k δ 5) (StandardModule k δ 5 2)) +
      Nat.choose 5 1 = Nat.choose 5 2 :=
    finrank_standardModule_succ_add_choose δ (p := 1) (by omega)
  have h1 : Nat.choose 5 1 = 5 := by decide
  have h2 : Nat.choose 5 2 = 10 := by decide
  omega

/-- The standard module with two arcs on six strands has rank nine. -/
theorem finrank_standardModule_six_two (δ : k) :
    Module.finrank k (RestrictScalars k (TL k δ 6) (StandardModule k δ 6 2)) = 9 := by
  have h : Module.finrank k (RestrictScalars k (TL k δ 6) (StandardModule k δ 6 2)) +
      Nat.choose 6 1 = Nat.choose 6 2 :=
    finrank_standardModule_succ_add_choose δ (p := 1) (by omega)
  have h1 : Nat.choose 6 1 = 6 := by decide
  have h2 : Nat.choose 6 2 = 15 := by decide
  omega

end

end TemperleyLiebB.StandardSanity
