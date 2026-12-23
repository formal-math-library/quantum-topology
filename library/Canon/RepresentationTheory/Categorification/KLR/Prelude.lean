import Canon.RepresentationTheory.Categorification.KLR.Grothendieck

noncomputable section

open QuiverHecke TensorProduct

namespace QuiverHecke

variable {k : Type*} [CommRing k] {I : Type*} {n : ℕ} {Q : Matrix I I (MvPolynomial (Fin 2) k)}
  {R : Set (FreeAlgebra k (Gen I n))}

/-- (P1) Hull induction: a property holding on scalars and generators and closed under sums and
products holds everywhere.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem Hull.induction_gen {P : Hull Q n R → Prop} (x : Hull Q n R)
    (h_alg : ∀ c : k, P (algebraMap k _ c)) (h_gen : ∀ g, P (Hull.gen Q n R g))
    (h_add : ∀ a b, P a → P b → P (a + b)) (h_mul : ∀ a b, P a → P b → P (a * b)) : P x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction y using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes]; exact h_alg c
  | grade1 g => exact h_gen g
  | mul a b ha hb => rw [map_mul]; exact h_mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact h_add _ _ ha hb

/-- (P1) The words in the generators span the hull over `k`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem Hull.span_words :
    Submodule.span k {x : Hull Q n R | ∃ l : List (Gen I n), x = (l.map (Hull.gen Q n R)).prod} =
      ⊤ := by
  set S := {x : Hull Q n R | ∃ l : List (Gen I n), x = (l.map (Hull.gen Q n R)).prod}
  have hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨l, rfl⟩ _ ⟨l', rfl⟩
    exact ⟨l ++ l', by rw [List.map_append, List.prod_append]⟩
  have hmul : ∀ a b, a ∈ Submodule.span k S → b ∈ Submodule.span k S →
      a * b ∈ Submodule.span k S := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span (hS x hx y hy)
      | zero => rw [mul_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hy
  refine eq_top_iff.2 fun x _ => Hull.induction_gen x (fun c => ?_) (fun g => ?_)
    (fun _ _ => add_mem) hmul
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span ⟨[], by simp only [List.map_nil, List.prod_nil]⟩)
  · exact Submodule.subset_span ⟨[g], by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]⟩

/-- The relation `1_i 1_{i'} = δ_{i i'} 1_i` in the hull.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
(2.1)–(2.3). -/
theorem Hull.gen_idem_mul_gen_idem [DecidableEq I] (i i' : Fin n → I) :
    Hull.gen Q n R (.idem i) * Hull.gen Q n R (.idem i') =
      if i = i' then Hull.gen Q n R (.idem i) else 0 := by
  have e := RingQuot.mkAlgHom_rel k (s := fun a b => Rel Q a b ∨ a ∈ R ∧ b = 0)
    (Or.inl (Rel.idem i i'))
  simp only [Hull.gen, ← map_mul, e]
  by_cases h : i = i' <;> simp only [h, ↓reduceIte, map_zero]

/-- A generator ends on its labels: `g · 1_{labels g} = g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
(2.1)–(2.3). -/
theorem Hull.gen_mul_gen_idem_labels (g : Gen I n) :
    Hull.gen Q n R g * Hull.gen Q n R (.idem g.labels) = Hull.gen Q n R g := by
  classical
  have hii : ∀ i : Fin n → I, Hull.gen Q n R (.idem i) * Hull.gen Q n R (.idem i) =
      Hull.gen Q n R (.idem i) := fun i => by rw [Hull.gen_idem_mul_gen_idem, if_pos rfl]
  cases g with
  | idem i => exact hii i
  | dot a i =>
    have e : Hull.gen Q n R (.dot a i) = Hull.gen Q n R (.idem i) * Hull.gen Q n R (.dot a i) *
        Hull.gen Q n R (.idem i) := by
      simp only [Hull.gen, ← map_mul]
      exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.dot a i))
    change _ * Hull.gen Q n R (.idem i) = _
    rw [e, mul_assoc, hii]
  | cross c i =>
    have e : Hull.gen Q n R (.cross c i) = Hull.gen Q n R (.idem (i ∘ sw c)) *
        Hull.gen Q n R (.cross c i) * Hull.gen Q n R (.idem i) := by
      simp only [Hull.gen, ← map_mul]
      exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.cross c i))
    change _ * Hull.gen Q n R (.idem i) = _
    rw [e, mul_assoc, hii]

/-- The top labels of a generator: `ν` for `1_ν`, `x_{a,ν}`; `s_c ν` for `τ_{c,ν}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
(2.1)–(2.3). -/
def Gen.topLabels : Gen I n → Fin n → I
  | .idem i | .dot _ i => i
  | .cross c i => i ∘ sw c

/-- A generator starts at its top labels: `1_{top g} · g = g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
(2.1)–(2.3). -/
theorem Hull.gen_idem_topLabels_mul_gen (g : Gen I n) :
    Hull.gen Q n R (.idem g.topLabels) * Hull.gen Q n R g = Hull.gen Q n R g := by
  classical
  have hii : ∀ i : Fin n → I, Hull.gen Q n R (.idem i) * Hull.gen Q n R (.idem i) =
      Hull.gen Q n R (.idem i) := fun i => by rw [Hull.gen_idem_mul_gen_idem, if_pos rfl]
  cases g with
  | idem i => exact hii i
  | dot a i =>
    have e : Hull.gen Q n R (.dot a i) = Hull.gen Q n R (.idem i) * Hull.gen Q n R (.dot a i) *
        Hull.gen Q n R (.idem i) := by
      simp only [Hull.gen, ← map_mul]
      exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.dot a i))
    change Hull.gen Q n R (.idem i) * _ = _
    rw [e]
    simp only [← mul_assoc, hii]
  | cross c i =>
    have e : Hull.gen Q n R (.cross c i) = Hull.gen Q n R (.idem (i ∘ sw c)) *
        Hull.gen Q n R (.cross c i) * Hull.gen Q n R (.idem i) := by
      simp only [Hull.gen, ← map_mul]
      exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.cross c i))
    change Hull.gen Q n R (.idem (i ∘ sw c)) * _ = _
    rw [e]
    simp only [← mul_assoc, hii]

end QuiverHecke

namespace KLR

variable {I : Type*}

/-- (P2) `Seq(ν)` is finite: every label lies in the support of `ν`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
prose preceding (2.9). -/
theorem seq_finite (m : ℕ) (ν : I →₀ ℕ) : (seq m ν).Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin m => (ν.support : Set I))
    fun _ => ν.support.finite_toSet).subset ?_
  intro i hi a _
  have h : i a ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val a)
  rw [show Finset.univ.val.map i = Finsupp.toMultiset ν from hi] at h
  exact (Finsupp.mem_toMultiset _ _).1 h

/-- (P2) `Seq(ν)` is stable under permuting the strands.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
prose preceding (2.9). -/
theorem comp_perm_mem_seq_iff {m : ℕ} {ν : I →₀ ℕ} (i : Fin m → I) (σ : Equiv.Perm (Fin m)) :
    i ∘ σ ∈ seq m ν ↔ i ∈ seq m ν := by
  have e : Finset.univ.val.map (i ∘ σ) = Finset.univ.val.map i := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  change Finset.univ.val.map (i ∘ σ) = _ ↔ Finset.univ.val.map i = _
  rw [e]

/-- (P2) The top labels of a generator lie in `Seq(ν)` iff its labels do.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
prose preceding (2.9). -/
theorem topLabels_mem_seq_iff {m : ℕ} {ν : I →₀ ℕ} (g : QuiverHecke.Gen I m) :
    g.topLabels ∈ seq m ν ↔ g.labels ∈ seq m ν := by
  cases g with
  | idem i => exact Iff.rfl
  | dot a i => exact Iff.rfl
  | cross c i => exact comp_perm_mem_seq_iff i (QuiverHecke.sw c)

end KLR

namespace SimpleGraph

variable {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]

variable (G k) in
/-- (P2) `1_ν` as a finite sum over `Seq(ν)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem klrUnit_eq_sum (ν : I →₀ ℕ) : G.klrUnit k ν =
    ∑ i ∈ (KLR.seq_finite ν.degree ν).toFinset, Hull.gen _ _ ∅ (.idem i) :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- (P2) Induction over the summands of `1_ν = Σ_{i ∈ Seq(ν)} 1_i`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem klrUnit_induction {ν : I →₀ ℕ} {P : G.KlrHull k ν.degree → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hidem : ∀ i ∈ KLR.seq ν.degree ν, P (Hull.gen _ _ ∅ (.idem i))) : P (G.klrUnit k ν) :=
  finsum_mem_induction P h0 hadd hidem

open scoped Classical in
/-- (P2) `1_i 1_ν = 1_i` for `i ∈ Seq(ν)`, and `0` otherwise.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem gen_idem_mul_klrUnit {ν : I →₀ ℕ} (i : Fin ν.degree → I) :
    (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) * G.klrUnit k ν =
      if i ∈ KLR.seq ν.degree ν then Hull.gen _ _ ∅ (.idem i) else 0 := by
  rw [klrUnit_eq_sum, Finset.mul_sum]
  simp_rw [Hull.gen_idem_mul_gen_idem]
  by_cases hi : i ∈ KLR.seq ν.degree ν
  · rw [Finset.sum_ite_eq, if_pos ((Set.Finite.mem_toFinset _).2 hi), if_pos hi]
  · rw [Finset.sum_ite_eq, if_neg (mt (Set.Finite.mem_toFinset _).1 hi), if_neg hi]

open scoped Classical in
/-- (P2) `1_ν 1_i = 1_i` for `i ∈ Seq(ν)`, and `0` otherwise.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem klrUnit_mul_gen_idem {ν : I →₀ ℕ} (i : Fin ν.degree → I) :
    G.klrUnit k ν * (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) =
      if i ∈ KLR.seq ν.degree ν then Hull.gen _ _ ∅ (.idem i) else 0 := by
  rw [klrUnit_eq_sum, Finset.sum_mul]
  simp_rw [Hull.gen_idem_mul_gen_idem]
  by_cases hi : i ∈ KLR.seq ν.degree ν
  · rw [Finset.sum_ite_eq', if_pos ((Set.Finite.mem_toFinset _).2 hi), if_pos hi]
  · rw [Finset.sum_ite_eq', if_neg (mt (Set.Finite.mem_toFinset _).1 hi), if_neg hi]

variable (G k) in
/-- (P2) `1_ν` is an idempotent.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem klrUnit_mul_self (ν : I →₀ ℕ) : G.klrUnit k ν * G.klrUnit k ν = G.klrUnit k ν := by
  classical
  exact klrUnit_induction (P := fun a => a * G.klrUnit k ν = a) (zero_mul _)
    (fun a b ha hb => by rw [add_mul, ha, hb]) fun i hi => by rw [gen_idem_mul_klrUnit, if_pos hi]

/-- (P2) A generator whose labels are not in `Seq(ν)` is killed by `1_ν` on the right.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem gen_mul_klrUnit_of_notMem {ν : I →₀ ℕ} (g : Gen I ν.degree)
    (hg : g.labels ∉ KLR.seq ν.degree ν) :
    (Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) * G.klrUnit k ν = 0 := by
  classical
  rw [← Hull.gen_mul_gen_idem_labels g, mul_assoc, gen_idem_mul_klrUnit, if_neg hg, mul_zero]

open scoped Classical in
/-- (P2) `g 1_ν = g` if the labels of `g` lie in `Seq(ν)`, else `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem gen_mul_klrUnit {ν : I →₀ ℕ} (g : Gen I ν.degree) :
    (Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) * G.klrUnit k ν =
      if g.labels ∈ KLR.seq ν.degree ν then Hull.gen _ _ ∅ g else 0 := by
  split_ifs with hg
  · rw [← Hull.gen_mul_gen_idem_labels g, mul_assoc, gen_idem_mul_klrUnit, if_pos hg]
  · exact gen_mul_klrUnit_of_notMem g hg

open scoped Classical in
/-- (P2) `1_ν g = g` if the labels of `g` lie in `Seq(ν)`, else `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem klrUnit_mul_gen {ν : I →₀ ℕ} (g : Gen I ν.degree) :
    G.klrUnit k ν * (Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) =
      if g.labels ∈ KLR.seq ν.degree ν then Hull.gen _ _ ∅ g else 0 := by
  rw [← Hull.gen_idem_topLabels_mul_gen g, ← mul_assoc, klrUnit_mul_gen_idem]
  by_cases hg : g.labels ∈ KLR.seq ν.degree ν
  · rw [if_pos ((KLR.topLabels_mem_seq_iff g).2 hg), if_pos hg]
  · rw [if_neg (mt (KLR.topLabels_mem_seq_iff g).1 hg), if_neg hg, zero_mul]

variable (G k) in
/-- (P2) `1_ν` is central in the hull.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25, prose. -/
theorem klrUnit_commute (ν : I →₀ ℕ) (x : G.KlrHull k ν.degree) : Commute (G.klrUnit k ν) x :=
  Hull.induction_gen x (fun c => (Algebra.commutes c _).symm)
    (fun g => by rw [Commute, SemiconjBy, klrUnit_mul_gen, gen_mul_klrUnit])
    (fun _ _ => Commute.add_right) fun _ _ => Commute.mul_right

section Degree

variable {m m' n : ℕ}

open scoped Classical in
/-- (P3) `deg(g ⊠ 1_j) = deg g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem klrDegree_sideLeft (h : m + m' = n) (j : Fin m' → I) (g : Gen I m) :
    G.klrDegree (g.sideLeft h j) = G.klrDegree g := by
  cases g with
  | idem i => rfl
  | dot a i => rfl
  | cross c i =>
    simp only [Gen.sideLeft, SimpleGraph.klrDegree, Function.comp_apply]
    have e1 : ∀ (x : Fin n) (y : Fin m), x.1 = y.1 → Fin.append i j (Fin.cast h.symm x) = i y :=
      fun x y hxy => by
        rw [show Fin.cast h.symm x = Fin.castAdd m' y from
            Fin.ext (by simp only [Fin.val_cast, hxy, Fin.val_castAdd]),
          Fin.append_left]
    have key : ∀ x y : I, x = i (lft c) → y = i (rgt c) →
        (-if x = y then (2 : ℤ) else if G.Adj x y then -1 else 0) =
          -if i (lft c) = i (rgt c) then 2 else if G.Adj (i (lft c)) (i (rgt c)) then -1 else 0 :=
      fun x y hx hy => by subst hx hy; rfl
    refine key _ _ (e1 _ _ ?_) (e1 _ _ ?_)
    · simp only [lft]
    · simp only [rgt, Nat.add_left_cancel_iff]

open scoped Classical in
/-- (P3) `deg(1_i ⊠ g) = deg g`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem klrDegree_sideRight (h : m + m' = n) (i : Fin m → I) (g : Gen I m') :
    G.klrDegree (g.sideRight h i) = G.klrDegree g := by
  have e2 : ∀ (j : Fin m' → I) (x : Fin n) (y : Fin m'), x.1 = m + y.1 →
      Fin.append i j (Fin.cast h.symm x) = j y := fun j x y hxy => by
    rw [show Fin.cast h.symm x = Fin.natAdd m y from
      Fin.ext (by simp only [Fin.val_cast, hxy, Fin.val_natAdd, Nat.add_left_cancel_iff]),
      Fin.append_right]
  cases g with
  | idem j => rfl
  | dot b j => rfl
  | cross c j =>
    simp only [Gen.sideRight, SimpleGraph.klrDegree, Function.comp_apply]
    have key : ∀ x y : I, x = j (lft c) → y = j (rgt c) →
        (-if x = y then (2 : ℤ) else if G.Adj x y then -1 else 0) =
          -if j (lft c) = j (rgt c) then 2 else if G.Adj (j (lft c)) (j (rgt c)) then -1 else 0 :=
      fun x y hx hy => by subst hx hy; rfl
    refine key _ _ (e2 j _ _ ?_) (e2 j _ _ ?_)
    · simp only [lft, Nat.add_left_cancel_iff]
    · simp only [rgt]; omega

end Degree

namespace KlrParabolicInclusion

variable {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)

/-- (P3) `ι(a ⊗ y) = ι(a 1_ν ⊗ y)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_tmul_mul_klrUnit (a : G.KlrHull k ν.degree) (y : G.KlrHull k ν'.degree) :
    ι.toHom (a ⊗ₜ y) = ι.toHom ((a * G.klrUnit k ν) ⊗ₜ y) := by
  have e1 : a ⊗ₜ[k] y = (a ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) * (1 ⊗ₜ y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have e2 : (a * G.klrUnit k ν) ⊗ₜ[k] y =
      (a ⊗ₜ[k] (1 : G.KlrHull k ν'.degree)) * (G.klrUnit k ν ⊗ₜ y) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [e1, e2, map_mul, map_mul, ι.map_unit_left]

/-- (P3) `ι(x ⊗ b) = ι(x ⊗ b 1_ν')`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_tmul_mul_klrUnit_right (x : G.KlrHull k ν.degree) (b : G.KlrHull k ν'.degree) :
    ι.toHom (x ⊗ₜ b) = ι.toHom (x ⊗ₜ (b * G.klrUnit k ν')) := by
  have e1 : x ⊗ₜ[k] b = ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] b) * (x ⊗ₜ 1) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have e2 : x ⊗ₜ[k] (b * G.klrUnit k ν') =
      ((1 : G.KlrHull k ν.degree) ⊗ₜ[k] b) * (x ⊗ₜ G.klrUnit k ν') := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [e1, e2, map_mul, map_mul, ι.map_unit_right]

open scoped Classical in
/-- (P3) `ι(g ⊗ 1) = Σ_{j ∈ Seq(ν')} g ⊠ 1_j` if the labels of `g` lie in `Seq(ν)`, else `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_gen_tmul_one (g : Gen I ν.degree) :
    ι.toHom ((Hull.gen _ _ ∅ g : G.KlrHull k ν.degree) ⊗ₜ 1) =
      if g.labels ∈ KLR.seq ν.degree ν then ∑ j ∈ (KLR.seq_finite ν'.degree ν').toFinset,
        Hull.gen _ μ.degree ∅ (g.sideLeft (by rw [← h, map_add]) j) else 0 := by
  split_ifs with hg
  · rw [ι.map_unit_right, klrUnit_eq_sum, tmul_sum, map_sum]
    exact Finset.sum_congr rfl fun j hj => ι.map_sideLeft g j hg ((Set.Finite.mem_toFinset _).1 hj)
  · rw [toHom_tmul_mul_klrUnit, gen_mul_klrUnit_of_notMem g hg, zero_tmul, map_zero]

open scoped Classical in
/-- (P3) `ι(1 ⊗ g) = Σ_{i ∈ Seq(ν)} 1_i ⊠ g` if the labels of `g` lie in `Seq(ν')`, else `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_one_tmul_gen (g : Gen I ν'.degree) :
    ι.toHom ((1 : G.KlrHull k ν.degree) ⊗ₜ (Hull.gen _ _ ∅ g : G.KlrHull k ν'.degree)) =
      if g.labels ∈ KLR.seq ν'.degree ν' then ∑ i ∈ (KLR.seq_finite ν.degree ν).toFinset,
        Hull.gen _ μ.degree ∅ (g.sideRight (by rw [← h, map_add]) i) else 0 := by
  split_ifs with hg
  · rw [ι.map_unit_left, klrUnit_eq_sum, sum_tmul, map_sum]
    exact Finset.sum_congr rfl fun i hi => ι.map_sideRight i g ((Set.Finite.mem_toFinset _).1 hi) hg
  · rw [toHom_tmul_mul_klrUnit_right, gen_mul_klrUnit_of_notMem g hg, tmul_zero, map_zero]

/-- (P3) `ι(1) = Σ_{i ∈ Seq(ν)} ι(1_i ⊗ 1)` (each summand given by `toHom_gen_tmul_one`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_one : ι.toHom 1 = ∑ i ∈ (KLR.seq_finite ν.degree ν).toFinset,
    ι.toHom ((Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) ⊗ₜ 1) := by
  rw [Algebra.TensorProduct.one_def, ι.map_unit_left, klrUnit_eq_sum, sum_tmul, map_sum]

/-- (P3) `ι(1)` is an idempotent (`ι` is multiplicative).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
unnumbered. -/
theorem toHom_one_mul_self : ι.toHom 1 * ι.toHom 1 = ι.toHom 1 := by
  rw [← map_mul, one_mul]

end KlrParabolicInclusion

end SimpleGraph
