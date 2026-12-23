import Canon.RepresentationTheory.Categorification.KLR.Module

noncomputable section

open QuiverHecke

namespace SimpleGraph.KlrModuleAgreement2

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- The free algebra into `R[ℤ]`, `g ↦ g T^{deg g}`. -/
def freeGrading (m : ℕ) : FreeAlgebra k (Gen I m) →ₐ[k] AddMonoidAlgebra (G.KlrHull k m) ℤ :=
  FreeAlgebra.lift k fun g => AddMonoidAlgebra.single (G.klrDegree g) (Hull.gen _ m ∅ g)

/-- `a` is homogeneous of degree `D` for `freeGrading`: its image is `[a] T^D`. -/
def IsHomAt (m : ℕ) (D : ℤ) (a : FreeAlgebra k (Gen I m)) : Prop :=
  freeGrading G k m a = AddMonoidAlgebra.single D (RingQuot.mkAlgHom k _ a : G.KlrHull k m)

open scoped Classical in
/-- KL's pairing `i · j` of two labels. -/
def pairing (a b : I) : ℤ := if a = b then 2 else if G.Adj a b then -1 else 0

variable {G k} {m : ℕ}

theorem pairing_comm (a b : I) : pairing G a b = pairing G b a := by
  unfold pairing
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h), G.adj_comm]

theorem pairing_self (a : I) : pairing G a a = 2 := if_pos rfl

theorem klrDegree_idem (ν : Fin m → I) : G.klrDegree (.idem ν) = 0 := rfl

theorem klrDegree_dot (a : Fin m) (ν : Fin m → I) : G.klrDegree (.dot a ν) = 2 := rfl

theorem klrDegree_cross (c : Fin (m - 1)) (ν : Fin m → I) :
    G.klrDegree (.cross c ν) = -pairing G (ν (lft c)) (ν (rgt c)) := rfl

theorem isHomAt_of_eq {d e : ℤ} {a : FreeAlgebra k (Gen I m)} (h : IsHomAt G k m d a)
    (hde : d = e) : IsHomAt G k m e a := hde ▸ h

theorem isHomAt_ι (g : Gen I m) : IsHomAt G k m (G.klrDegree g) (FreeAlgebra.ι k g) := by
  rw [IsHomAt, freeGrading, FreeAlgebra.lift_ι_apply]
  rfl

theorem isHomAt_zero (D : ℤ) : IsHomAt G k m D 0 := by
  rw [IsHomAt, map_zero, map_zero, AddMonoidAlgebra.single_zero]

theorem isHomAt_one : IsHomAt G k m 0 1 := by
  rw [IsHomAt, map_one, map_one, AddMonoidAlgebra.one_def]

theorem isHomAt_mul {d e : ℤ} {a b : FreeAlgebra k (Gen I m)} (ha : IsHomAt G k m d a)
    (hb : IsHomAt G k m e b) : IsHomAt G k m (d + e) (a * b) := by
  rw [IsHomAt, map_mul, ha, hb, AddMonoidAlgebra.single_mul_single, map_mul]

theorem isHomAt_add {d : ℤ} {a b : FreeAlgebra k (Gen I m)} (ha : IsHomAt G k m d a)
    (hb : IsHomAt G k m d b) : IsHomAt G k m d (a + b) := by
  rw [IsHomAt, map_add, ha, hb, map_add, AddMonoidAlgebra.single_add]

theorem isHomAt_sub {d : ℤ} {a b : FreeAlgebra k (Gen I m)} (ha : IsHomAt G k m d a)
    (hb : IsHomAt G k m d b) : IsHomAt G k m d (a - b) := by
  rw [IsHomAt, map_sub, ha, hb, map_sub, AddMonoidAlgebra.single_sub]

theorem isHomAt_neg {d : ℤ} {a : FreeAlgebra k (Gen I m)} (ha : IsHomAt G k m d a) :
    IsHomAt G k m d (-a) := by
  rw [IsHomAt, map_neg, ha, map_neg, AddMonoidAlgebra.single_neg]

theorem isHomAt_smul {d : ℤ} (c : k) {a : FreeAlgebra k (Gen I m)} (ha : IsHomAt G k m d a) :
    IsHomAt G k m d (c • a) := by
  rw [IsHomAt, map_smul, ha, AddMonoidAlgebra.smul_single, map_smul]

theorem isHomAt_sum {ι : Type*} {d : ℤ} (s : Finset ι) {f : ι → FreeAlgebra k (Gen I m)}
    (hf : ∀ x ∈ s, IsHomAt G k m d (f x)) : IsHomAt G k m d (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isHomAt_zero d
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact isHomAt_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

theorem isHomAt_pow {d : ℤ} {a : FreeAlgebra k (Gen I m)} (ha : IsHomAt G k m d a) (n : ℕ) :
    IsHomAt G k m (n * d) (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isHomAt_of_eq isHomAt_one (by rw [Nat.cast_zero, zero_mul])
  | succ n ih => rw [pow_succ]; exact isHomAt_of_eq (isHomAt_mul ih ha) (by push_cast; ring)

theorem isHomAt_prod_ofFn {m' : ℕ} {dy : ℤ} {y : Fin m' → FreeAlgebra k (Gen I m)}
    (hy : ∀ j, IsHomAt G k m dy (y j)) (s : Fin m' → ℕ) :
    IsHomAt G k m ((∑ j, (s j : ℤ)) * dy) (List.ofFn fun j => y j ^ s j).prod := by
  induction m' with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil]
    exact isHomAt_of_eq isHomAt_one (by rw [Finset.univ_eq_empty, Finset.sum_empty, zero_mul])
  | succ m' ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    exact isHomAt_of_eq (isHomAt_mul (isHomAt_pow (hy 0) (s 0))
      (ih (fun j => hy j.succ) fun j => s j.succ)) (by ring)

theorem sum_eq_of_isHomogeneous {m' : ℕ} {f : MvPolynomial (Fin m') k} {n : ℕ}
    (hf : f.IsHomogeneous n) {s : Fin m' →₀ ℕ} (hs : s ∈ f.support) : ∑ j, s j = n := by
  have h : Finsupp.weight 1 s = n := hf (MvPolynomial.mem_support_iff.1 hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • (1 : Fin m' → ℕ) i)
    (fun _ => zero_smul _ _)] at h
  simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h

theorem isHomAt_evalMul {m' : ℕ} {f : MvPolynomial (Fin m') k} {n : ℕ} (hf : f.IsHomogeneous n)
    {y : Fin m' → FreeAlgebra k (Gen I m)} {e : FreeAlgebra k (Gen I m)} {dy de : ℤ}
    (hy : ∀ j, IsHomAt G k m dy (y j)) (he : IsHomAt G k m de e) :
    IsHomAt G k m (n * dy + de) (evalMul f y e) := by
  refine isHomAt_sum _ fun s hs => isHomAt_smul _ (isHomAt_of_eq
    (isHomAt_mul (isHomAt_prod_ofFn hy s) he) ?_)
  rw [← sum_eq_of_isHomogeneous hf hs]
  push_cast
  rfl

theorem isHomAt_braidRHS {f : MvPolynomial (Fin 2) k} {n : ℕ} (hf : f.IsHomogeneous n)
    {x₀ x₁ x₂ e : FreeAlgebra k (Gen I m)} {dy de : ℤ} (h₀ : IsHomAt G k m dy x₀)
    (h₁ : IsHomAt G k m dy x₁) (h₂ : IsHomAt G k m dy x₂) (he : IsHomAt G k m de e) :
    IsHomAt G k m ((n - 1) * dy + de) (braidRHS f x₀ x₁ x₂ e) := by
  refine isHomAt_sum _ fun s hs => isHomAt_sum _ fun p hp => isHomAt_smul _ (isHomAt_of_eq
    (isHomAt_mul (isHomAt_mul (isHomAt_mul (isHomAt_pow h₀ p) (isHomAt_pow h₂ (s 0 - 1 - p)))
      (isHomAt_pow h₁ (s 1))) he) ?_)
  have hn := sum_eq_of_isHomogeneous hf hs
  rw [Fin.sum_univ_two] at hn
  have hp' := Finset.mem_range.1 hp
  have c₁ : ((s 0 - 1 - p : ℕ) : ℤ) = s 0 - 1 - p := by omega
  have c₂ : (n : ℤ) = s 0 + s 1 := by omega
  rw [c₁, c₂]
  ring

/-- `klrQ` mapped to `k` is `0` on equal labels, `u + v` on adjacent ones, else `1`. -/
theorem klrQ_map_cases (a b : I) :
    (a = b ∧ G.klrQ.map (MvPolynomial.map (Int.castRingHom k)) a b = 0) ∨
      (a ≠ b ∧ G.Adj a b ∧ G.klrQ.map (MvPolynomial.map (Int.castRingHom k)) a b =
        MvPolynomial.X 0 + MvPolynomial.X 1) ∨
      (a ≠ b ∧ ¬G.Adj a b ∧ G.klrQ.map (MvPolynomial.map (Int.castRingHom k)) a b = 1) := by
  simp only [Matrix.map_apply, klrQ]
  by_cases h : a = b
  · exact Or.inl ⟨h, by rw [if_pos h, map_zero]⟩
  · by_cases h' : G.Adj a b
    · refine Or.inr (Or.inl ⟨h, h', ?_⟩)
      rw [if_neg h, if_pos h', map_add, MvPolynomial.map_X, MvPolynomial.map_X]
    · exact Or.inr (Or.inr ⟨h, h', by rw [if_neg h, if_neg h', map_one]⟩)

theorem pairing_of_adj {a b : I} (h : a ≠ b) (h' : G.Adj a b) : pairing G a b = -1 := by
  unfold pairing
  rw [if_neg h, if_pos h']

theorem pairing_of_not_adj {a b : I} (h : a ≠ b) (h' : ¬G.Adj a b) : pairing G a b = 0 := by
  unfold pairing
  rw [if_neg h, if_neg h']

theorem sw_apply_of_far {i j : Fin (m - 1)} (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    sw j (lft i) = lft i ∧ sw j (rgt i) = rgt i := by
  have v : ∀ a b : Fin m, a.1 ≠ b.1 → a ≠ b := fun a b hab e => hab (congrArg Fin.val e)
  refine ⟨Equiv.swap_apply_of_ne_of_ne (v _ _ ?_) (v _ _ ?_),
    Equiv.swap_apply_of_ne_of_ne (v _ _ ?_) (v _ _ ?_)⟩ <;> simp only [lft, rgt] <;> omega

/-- Every defining relation of the hull is homogeneous. -/
theorem rel_isHomAt {a b : FreeAlgebra k (Gen I m)}
    (h : Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b) :
    ∃ D, IsHomAt G k m D a ∧ IsHomAt G k m D b := by
  have hdot : ∀ (a : Fin m) (ν : Fin m → I), IsHomAt G k m 2 (FreeAlgebra.ι k (.dot a ν)) :=
    fun a ν => isHomAt_of_eq (isHomAt_ι _) (klrDegree_dot a ν)
  have hidem : ∀ ν : Fin m → I, IsHomAt G k m 0 (FreeAlgebra.ι k (.idem ν)) :=
    fun ν => isHomAt_ι (.idem ν)
  cases h with
  | idem ν ν' =>
    refine ⟨0, isHomAt_of_eq (isHomAt_mul (hidem ν) (hidem ν')) (add_zero 0), ?_⟩
    split_ifs
    · exact hidem ν
    · exact isHomAt_zero 0
  | dot a ν =>
    exact ⟨_, hdot a ν, isHomAt_of_eq (isHomAt_mul (isHomAt_mul (hidem ν) (hdot a ν)) (hidem ν))
      (by ring)⟩
  | cross c ν =>
    exact ⟨_, isHomAt_ι _, isHomAt_of_eq (isHomAt_mul (isHomAt_mul (hidem _) (isHomAt_ι _))
      (hidem ν)) (by ring)⟩
  | dot_comm a b ν =>
    exact ⟨_, isHomAt_mul (hdot a ν) (hdot b ν), isHomAt_mul (hdot b ν) (hdot a ν)⟩
  | quad c ν =>
    have hl : (ν ∘ sw c) (lft c) = ν (rgt c) := congrArg ν (Equiv.swap_apply_left _ _)
    have hr : (ν ∘ sw c) (rgt c) = ν (lft c) := congrArg ν (Equiv.swap_apply_right _ _)
    refine ⟨_, isHomAt_mul (isHomAt_ι _) (isHomAt_ι _), ?_⟩
    rw [klrDegree_cross, klrDegree_cross, hl, hr, pairing_comm (ν (rgt c))]
    rcases klrQ_map_cases (G := G) (k := k) (ν (lft c)) (ν (rgt c)) with
      ⟨_, hQ⟩ | ⟨h, h', hQ⟩ | ⟨h, h', hQ⟩
    · rw [hQ]
      simp only [evalMul, MvPolynomial.support_zero, Finset.sum_empty]
      exact isHomAt_zero _
    · rw [hQ]
      refine isHomAt_of_eq (isHomAt_evalMul ((MvPolynomial.isHomogeneous_X k 0).add
        (MvPolynomial.isHomogeneous_X k 1)) (dy := 2) (fun j => ?_) (hidem ν)) ?_
      · fin_cases j
        · exact hdot _ ν
        · exact hdot _ ν
      · rw [pairing_of_adj h h']
        ring
    · rw [hQ]
      refine isHomAt_of_eq (isHomAt_evalMul (MvPolynomial.isHomogeneous_one _ _) (dy := 2)
        (fun j => ?_) (hidem ν)) ?_
      · fin_cases j
        · exact hdot _ ν
        · exact hdot _ ν
      · rw [pairing_of_not_adj h h']
        ring
  | far i j ν h =>
    obtain ⟨h₁, h₂⟩ := sw_apply_of_far h
    obtain ⟨h₃, h₄⟩ := sw_apply_of_far (i := j) (j := i) (h.symm)
    refine ⟨_, isHomAt_mul (isHomAt_ι _) (isHomAt_ι _), isHomAt_of_eq
      (isHomAt_mul (isHomAt_ι _) (isHomAt_ι _)) ?_⟩
    simp only [klrDegree_cross, Function.comp_apply, h₁, h₂, h₃, h₄]
    ring
  | braid i j ν h =>
    have v : ∀ a b : Fin m, a.1 ≠ b.1 → a ≠ b := fun a b hab e => hab (congrArg Fin.val e)
    have hlj : lft j = rgt i := Fin.ext (by simp only [lft, rgt]; omega)
    have f₁ : sw j (rgt i) = rgt j := by rw [← hlj]; exact Equiv.swap_apply_left _ _
    have f₂ : sw j (rgt j) = rgt i := by rw [← hlj]; exact Equiv.swap_apply_right _ _
    have f₃ : sw j (lft i) = lft i := by
      rw [sw, hlj]
      exact Equiv.swap_apply_of_ne_of_ne (v _ _ (by simp only [lft, rgt]; omega))
        (v _ _ (by simp only [lft, rgt]; omega))
    have f₄ : sw i (lft i) = rgt i := Equiv.swap_apply_left _ _
    have f₅ : sw i (rgt i) = lft i := Equiv.swap_apply_right _ _
    have f₆ : sw i (rgt j) = rgt j :=
      Equiv.swap_apply_of_ne_of_ne (v _ _ (by simp only [lft, rgt]; omega))
        (v _ _ (by simp only [rgt]; omega))
    have hA : IsHomAt G k m (-pairing G (ν (lft i)) (ν (rgt i)) - pairing G (ν (lft i)) (ν (rgt j))
        - pairing G (ν (rgt i)) (ν (rgt j)))
        (FreeAlgebra.ι k (.cross j (ν ∘ sw j ∘ sw i)) * FreeAlgebra.ι k (.cross i (ν ∘ sw j)) *
          FreeAlgebra.ι k (.cross j ν)) := by
      refine isHomAt_of_eq (isHomAt_mul (isHomAt_mul (isHomAt_ι _) (isHomAt_ι _)) (isHomAt_ι _)) ?_
      simp only [klrDegree_cross, Function.comp_apply, hlj, f₁, f₂, f₃, f₅, f₆]
      ring
    have hB : IsHomAt G k m (-pairing G (ν (lft i)) (ν (rgt i)) - pairing G (ν (lft i)) (ν (rgt j))
        - pairing G (ν (rgt i)) (ν (rgt j)))
        (FreeAlgebra.ι k (.cross i (ν ∘ sw i ∘ sw j)) * FreeAlgebra.ι k (.cross j (ν ∘ sw i)) *
          FreeAlgebra.ι k (.cross i ν)) := by
      refine isHomAt_of_eq (isHomAt_mul (isHomAt_mul (isHomAt_ι _) (isHomAt_ι _)) (isHomAt_ι _)) ?_
      simp only [klrDegree_cross, Function.comp_apply, hlj, f₁, f₃, f₄, f₅, f₆]
      ring
    refine ⟨_, isHomAt_sub hA hB, ?_⟩
    split_ifs with hac
    · rw [← hac, pairing_self, pairing_comm (ν (rgt i))]
      rcases klrQ_map_cases (G := G) (k := k) (ν (lft i)) (ν (rgt i)) with
        ⟨_, hQ⟩ | ⟨h, h', hQ⟩ | ⟨h, h', hQ⟩
      · rw [hQ]
        simp only [braidRHS, MvPolynomial.support_zero, Finset.sum_empty]
        exact isHomAt_zero _
      · rw [hQ]
        refine isHomAt_of_eq (isHomAt_braidRHS ((MvPolynomial.isHomogeneous_X k 0).add
          (MvPolynomial.isHomogeneous_X k 1)) (hdot _ ν) (hdot _ ν) (hdot _ ν) (hidem ν)) ?_
        rw [pairing_of_adj h h']
        ring
      · rw [hQ]
        refine isHomAt_of_eq (isHomAt_braidRHS (MvPolynomial.isHomogeneous_one _ _)
          (hdot _ ν) (hdot _ ν) (hdot _ ν) (hidem ν)) ?_
        rw [pairing_of_not_adj h h']
        ring
    · exact isHomAt_zero _
  | mixed i a ν =>
    refine ⟨_, isHomAt_sub (isHomAt_mul (isHomAt_ι _) (hdot a ν))
      (isHomAt_of_eq (isHomAt_mul (hdot _ _) (isHomAt_ι _)) (add_comm _ _)), ?_⟩
    split_ifs with h₁ h₂ h₃
    · rw [klrDegree_cross, h₁, pairing_self]
      exact isHomAt_of_eq (isHomAt_neg (hidem ν)) (by ring)
    · rw [klrDegree_cross, h₁, pairing_self]
      exact isHomAt_of_eq (hidem ν) (by ring)
    · exact isHomAt_zero _
    · exact isHomAt_zero _

variable (G k m) in
/-- The grading of the hull: the algebra map `R → R[ℤ]`, `g ↦ g T^{deg g}` on the generators.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose.
Catalogue: qt-def-standard-projective-modules-p-i-and-p. -/
def grading : G.KlrHull k m →ₐ[k] AddMonoidAlgebra (G.KlrHull k m) ℤ :=
  RingQuot.liftAlgHom k ⟨freeGrading G k m, fun a b h => by
    rcases h with h | ⟨h, -⟩
    · obtain ⟨D, ha, hb⟩ := rel_isHomAt h
      rw [IsHomAt] at ha hb
      rw [ha, hb, RingQuot.mkAlgHom_rel k
        (s := fun a b => Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b ∨
          a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0) (Or.inl h)]
    · exact h.elim⟩

theorem grading_gen (g : Gen I m) :
    grading G k m (Hull.gen _ m ∅ g) =
      AddMonoidAlgebra.single (G.klrDegree g) (Hull.gen _ m ∅ g) := by
  rw [grading, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact isHomAt_ι g

theorem grading_prod (l : List (Gen I m)) :
    grading G k m (l.map (Hull.gen _ m ∅)).prod =
      AddMonoidAlgebra.single (l.map G.klrDegree).sum (l.map (Hull.gen _ m ∅)).prod := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, map_one, List.map_nil, List.sum_nil,
      AddMonoidAlgebra.one_def]
  | cons g l ih => rw [List.map_cons, List.prod_cons, map_mul, grading_gen, ih,
      AddMonoidAlgebra.single_mul_single, List.map_cons, List.sum_cons]

/-- On the degree-`d` part of the hull, `grading` is `x ↦ x T^d`. -/
theorem grading_of_mem {d : ℤ} {x : G.KlrHull k m} (hx : x ∈ G.klrGradedPart k m d) :
    grading G k m x = AddMonoidAlgebra.single d x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    rw [grading_prod, hl]
  | zero => rw [map_zero, AddMonoidAlgebra.single_zero]
  | add y z _ _ hy hz => rw [map_add, hy, hz, AddMonoidAlgebra.single_add]
  | smul c y _ hy => rw [map_smul, hy, AddMonoidAlgebra.smul_single]

variable (G k m) in
/-- The degree-`d` component `x ↦ x_d` of the hull. -/
def component (d : ℤ) : G.KlrHull k m →ₗ[k] G.KlrHull k m where
  toFun x := (grading G k m x).coeff d
  map_add' x y := by rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c x := by rw [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]; rfl

theorem component_of_mem {d e : ℤ} {x : G.KlrHull k m} (hx : x ∈ G.klrGradedPart k m e) :
    component G k m d x = if e = d then x else 0 := by
  change (grading G k m x).coeff d = _
  rw [grading_of_mem hx, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem gen_mem_klrGradedPart (g : Gen I m) :
    (Hull.gen _ m ∅ g : G.KlrHull k m) ∈ G.klrGradedPart k m (G.klrDegree g) :=
  Submodule.subset_span ⟨[g], by rw [List.map_singleton, List.sum_singleton],
    by rw [List.map_singleton, List.prod_singleton]⟩

theorem one_mem_klrGradedPart : (1 : G.KlrHull k m) ∈ G.klrGradedPart k m 0 :=
  Submodule.subset_span ⟨[], by rw [List.map_nil, List.sum_nil],
    by rw [List.map_nil, List.prod_nil]⟩

/-- `R_d R_e ⊆ R_{d+e}`. -/
theorem mul_mem_klrGradedPart {d e : ℤ} {x y : G.KlrHull k m} (hx : x ∈ G.klrGradedPart k m d)
    (hy : y ∈ G.klrGradedPart k m e) : x * y ∈ G.klrGradedPart k m (d + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l', hl', rfl⟩ := hy
      refine Submodule.subset_span ⟨l ++ l', ?_, ?_⟩
      · rw [List.map_append, List.sum_append, hl, hl']
      · rw [List.map_append, List.prod_append]
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem mul_mem_iSup_klrGradedPart {x y : G.KlrHull k m} (hx : x ∈ ⨆ d, G.klrGradedPart k m d)
    (hy : y ∈ ⨆ d, G.klrGradedPart k m d) : x * y ∈ ⨆ d, G.klrGradedPart k m d := by
  induction hx using Submodule.iSup_induction' with
  | mem d x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem e y hy => exact Submodule.mem_iSup_of_mem (d + e) (mul_mem_klrGradedPart hx hy)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz

/-- The degree parts span the hull. -/
theorem iSup_klrGradedPart : ⨆ d, G.klrGradedPart k m d = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem 0 one_mem_klrGradedPart)
  | grade1 g => exact Submodule.mem_iSup_of_mem _ (gen_mem_klrGradedPart g)
  | mul a b ha hb => rw [map_mul]; exact mul_mem_iSup_klrGradedPart ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The degree parts are independent. -/
theorem iSupIndep_klrGradedPart : iSupIndep (G.klrGradedPart k m) := by
  refine iSupIndep_def.2 fun d => Submodule.disjoint_def.2 fun x hx hx' => ?_
  have hker : (⨆ (e : ℤ) (_ : e ≠ d), G.klrGradedPart k m e) ≤
      LinearMap.ker (component G k m d) :=
    iSup₂_le fun e he y hy => by rw [LinearMap.mem_ker, component_of_mem hy, if_neg he]
  have h := hker hx'
  rwa [LinearMap.mem_ker, component_of_mem hx, if_pos rfl] at h

/-- KL's grading of `R(ν)` is a grading: the parts `klrGradedPart d` (the spans of the words of
degree `d`) form an internal direct sum of the hull.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose.
Catalogue: qt-def-standard-projective-modules-p-i-and-p. -/
theorem klrGradedPart_isInternal : DirectSum.IsInternal (G.klrGradedPart k m) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_klrGradedPart, iSup_klrGradedPart⟩

open scoped Classical in
theorem idem_mul_idem (j j' : Fin m → I) :
    (Hull.gen _ m ∅ (.idem j) * Hull.gen _ m ∅ (.idem j') : G.KlrHull k m) =
      if j = j' then Hull.gen _ m ∅ (.idem j) else 0 := by
  have e : (Hull.gen _ m ∅ (.idem j) * Hull.gen _ m ∅ (.idem j') : G.KlrHull k m) =
      RingQuot.mkAlgHom k _ (if j = j' then FreeAlgebra.ι k (Gen.idem j) else 0) := by
    simp only [Hull.gen, ← map_mul]
    exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.idem _ _))
  rw [e]
  split_ifs
  · rfl
  · exact map_zero _

theorem dot_sandwich (a : Fin m) (ν : Fin m → I) :
    (Hull.gen _ m ∅ (.dot a ν) : G.KlrHull k m) =
      Hull.gen _ m ∅ (.idem ν) * Hull.gen _ m ∅ (.dot a ν) * Hull.gen _ m ∅ (.idem ν) := by
  simp only [Hull.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.dot a ν))

theorem cross_sandwich (c : Fin (m - 1)) (ν : Fin m → I) :
    (Hull.gen _ m ∅ (.cross c ν) : G.KlrHull k m) =
      Hull.gen _ m ∅ (.idem (ν ∘ sw c)) * Hull.gen _ m ∅ (.cross c ν) *
        Hull.gen _ m ∅ (.idem ν) := by
  simp only [Hull.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.cross c ν))

theorem idem_sandwich (ν : Fin m → I) :
    (Hull.gen _ m ∅ (.idem ν) : G.KlrHull k m) =
      Hull.gen _ m ∅ (.idem ν) * Hull.gen _ m ∅ (.idem ν) * Hull.gen _ m ∅ (.idem ν) := by
  rw [idem_mul_idem, if_pos rfl, idem_mul_idem, if_pos rfl]

open scoped Classical in
theorem idem_mul_sum (S : Finset (Fin m → I)) (j : Fin m → I) :
    (Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) * ∑ j' ∈ S, Hull.gen _ m ∅ (.idem j') =
      if j ∈ S then Hull.gen _ m ∅ (.idem j) else 0 := by
  rw [Finset.mul_sum]
  simp only [idem_mul_idem, Finset.sum_ite_eq]

open scoped Classical in
theorem sum_mul_idem (S : Finset (Fin m → I)) (j : Fin m → I) :
    (∑ j' ∈ S, Hull.gen _ m ∅ (.idem j') : G.KlrHull k m) * Hull.gen _ m ∅ (.idem j) =
      if j ∈ S then Hull.gen _ m ∅ (.idem j) else 0 := by
  rw [Finset.sum_mul]
  simp only [idem_mul_idem, Finset.sum_ite_eq']

open scoped Classical in
theorem sum_mul_of_sandwich (S : Finset (Fin m → I)) {x : G.KlrHull k m} {t s : Fin m → I}
    (hx : x = Hull.gen _ m ∅ (.idem t) * x * Hull.gen _ m ∅ (.idem s)) :
    (∑ j ∈ S, Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) * x = if t ∈ S then x else 0 := by
  conv_lhs => rw [hx]
  rw [← mul_assoc, ← mul_assoc, sum_mul_idem]
  split_ifs
  · exact hx.symm
  · rw [zero_mul, zero_mul]

open scoped Classical in
theorem mul_sum_of_sandwich (S : Finset (Fin m → I)) {x : G.KlrHull k m} {t s : Fin m → I}
    (hx : x = Hull.gen _ m ∅ (.idem t) * x * Hull.gen _ m ∅ (.idem s)) :
    x * ∑ j ∈ S, (Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) = if s ∈ S then x else 0 := by
  conv_lhs => rw [hx]
  rw [mul_assoc, idem_mul_sum]
  split_ifs
  · exact hx.symm
  · rw [mul_zero]

theorem sum_mul_mul_sum_of_sandwich (S : Finset (Fin m → I)) {x : G.KlrHull k m}
    {t s : Fin m → I} (hx : x = Hull.gen _ m ∅ (.idem t) * x * Hull.gen _ m ∅ (.idem s))
    (hts : s ∈ S → t ∈ S) :
    (∑ j ∈ S, Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) * x *
        ∑ j ∈ S, (Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) =
      x * ∑ j ∈ S, (Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) := by
  classical
  rw [mul_assoc, mul_sum_of_sandwich S hx]
  split_ifs with hs
  · rw [sum_mul_of_sandwich S hx, if_pos (hts hs)]
  · rw [mul_zero]

/-- For `S` closed under the transpositions `s_c`, `e_S = Σ_{j ∈ S} 1_j` satisfies
`e_S x e_S = x e_S` for every `x` of the hull. -/
theorem sum_mul_mul_sum (S : Finset (Fin m → I)) (hS : ∀ j ∈ S, ∀ c : Fin (m - 1), j ∘ sw c ∈ S)
    (x : G.KlrHull k m) :
    (∑ j ∈ S, Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) * x *
        ∑ j ∈ S, (Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) =
      x * ∑ j ∈ S, (Hull.gen _ m ∅ (.idem j) : G.KlrHull k m) := by
  set e : G.KlrHull k m := ∑ j ∈ S, Hull.gen _ m ∅ (.idem j) with he
  have hee : e * e = e := by
    rw [he, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => by rw [idem_mul_sum, if_pos hj]
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc, hee]
  | grade1 g =>
    change e * Hull.gen _ m ∅ g * e = Hull.gen _ m ∅ g * e
    cases g with
    | idem ν => exact sum_mul_mul_sum_of_sandwich S (idem_sandwich ν) id
    | dot a ν => exact sum_mul_mul_sum_of_sandwich S (dot_sandwich a ν) id
    | cross c ν => exact sum_mul_mul_sum_of_sandwich S (cross_sandwich c ν) fun h => hS ν h c
  | mul a b ha hb =>
    rw [map_mul]
    calc e * (RingQuot.mkAlgHom k _ a * RingQuot.mkAlgHom k _ b) * e
        = e * RingQuot.mkAlgHom k _ a * (e * RingQuot.mkAlgHom k _ b * e) := by
          rw [hb]; simp only [mul_assoc]
      _ = e * RingQuot.mkAlgHom k _ a * e * RingQuot.mkAlgHom k _ b * e := by
          simp only [mul_assoc]
      _ = RingQuot.mkAlgHom k _ a * (e * RingQuot.mkAlgHom k _ b * e) := by
          rw [ha]; simp only [mul_assoc]
      _ = RingQuot.mkAlgHom k _ a * RingQuot.mkAlgHom k _ b * e := by
          rw [hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, add_mul, ha, hb]

/-- `Seq(ν)` on `|ν|` strands is finite. -/
theorem seq_finite (ν : I →₀ ℕ) : (KLR.seq ν.degree ν).Finite :=
  (Set.Finite.pi (t := fun _ : Fin ν.degree => (ν.support : Set I))
    fun _ => ν.support.finite_toSet).subset fun i (hi : Finset.univ.val.map i = _) b _ => by
      have : i b ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
      rw [hi, Finsupp.mem_toMultiset] at this
      exact this

/-- `Seq(ν)` is closed under the transpositions `s_c`. -/
theorem seq_comp_sw {ν : I →₀ ℕ} {j : Fin ν.degree → I} (hj : j ∈ KLR.seq ν.degree ν)
    (c : Fin (ν.degree - 1)) : j ∘ sw c ∈ KLR.seq ν.degree ν := by
  change Finset.univ.val.map (j ∘ sw c) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact hj

end SimpleGraph.KlrModuleAgreement2
