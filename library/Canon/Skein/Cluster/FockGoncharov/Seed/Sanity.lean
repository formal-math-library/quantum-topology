import Canon.Skein.Cluster.FockGoncharov.Seed

noncomputable section

open Module

namespace ClusterEnsemble.Sanity

/-- The exchange matrix of `A₂`. -/
def a2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The exchange matrix of `B₂` with `d = (1, 2)`. -/
def b2Int : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -1, 0]

/-- A rank-3 exchange matrix with `d = (1, 1, 2)`. -/
def k3Int : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 2; -1, 0, 2; -1, -1, 0]

/-- The seed `A₂`. -/
def a2 : Seed (Fin 2) where
  frozen := ∅
  ε := a2Int.map (↑)
  ε_int i j _ := ⟨a2Int i j, rfl⟩
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [a2Int]

/-- The seed `B₂`, `d = (1, 2)`. -/
def b2 : Seed (Fin 2) where
  frozen := ∅
  ε := b2Int.map (↑)
  ε_int i j _ := ⟨b2Int i j, rfl⟩
  d := ![1, 2]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [b2Int]

/-- A rank-3 seed with a non-trivial left kernel. -/
def k3 : Seed (Fin 3) where
  frozen := ∅
  ε := k3Int.map (↑)
  ε_int i j _ := ⟨k3Int i j, rfl⟩
  d := ![1, 1, 2]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num [k3Int]

/-- A seed with every vertex and a non-integral exchange function. -/
def fr : Seed (Fin 2) where
  frozen := Set.univ
  ε := !![0, 1 / 2; -1 / 2, 0]
  ε_int i j h := absurd ⟨Set.mem_univ i, Set.mem_univ j⟩ h
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  skew i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The lattice seed of `B₂` on `ℤ²`. -/
def b2L : LatticeSeed (Fin 2) (Fin 2 → ℤ) := b2.toLatticeSeed

/-- The lattice seed of `A₂`: `Λ = ℤ²` with its standard basis, `I₀ = ∅`, `(e₁, e₂) = 1`,
`d₁ = d₂ = 1` (FG, §1.2, Definition 1.4). -/
def a2L : LatticeSeed (Fin 2) (Fin 2 → ℤ) := a2.toLatticeSeed

/-- `(e_i, e_j) = ε_ij / d_j` on the lattice seed `ℤ[I]` of `(I, I₀, ε, d)`. -/
theorem toLatticeSeed_form_basis {I : Type*} [Fintype I] [DecidableEq I] (s : Seed I) (i j : I) :
    s.toLatticeSeed.form (s.toLatticeSeed.basis i) (s.toLatticeSeed.basis j) = s.ε i j / s.d j := by
  simp only [Seed.toLatticeSeed, Pi.basisFun_apply, LinearMap.mk₂_apply, Pi.single_apply,
    Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Definition 1.6 → 1.4 → 1.6 is the identity: `((e_i, e_j) := ε_ij d_j⁻¹) d_j = ε_ij`. -/
theorem toSeed_toLatticeSeed {I : Type*} [Fintype I] [DecidableEq I] (s : Seed I) :
    s.toLatticeSeed.toSeed = s := by
  refine Seed.ext rfl ?_ rfl
  ext i j
  show s.toLatticeSeed.form (s.toLatticeSeed.basis i) (s.toLatticeSeed.basis j) * s.d j = s.ε i j
  rw [toLatticeSeed_form_basis]
  exact div_mul_cancel₀ _ (by exact_mod_cast (s.d_pos j).ne')

/-- `Λ = ℤ²`, `(e₁, e₂) = 1`, `d = (1, 1)` is a seed with `ε₁₂ = 1`. -/
theorem latticeSeed_a2 :
    a2.toLatticeSeed.form (a2.toLatticeSeed.basis 0) (a2.toLatticeSeed.basis 1) = 1 ∧
      a2.toLatticeSeed.toSeed.ε 0 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [toLatticeSeed_form_basis]; norm_num [a2, a2Int]
  · rw [toSeed_toLatticeSeed]; norm_num [a2, a2Int]

/-- Multipliers `(2, 2)` (gcd `2`) never occur in a seed. -/
theorem latticeSeed_not_gcd : ¬ ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ), s.d = ![2, 2] := by
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) ∣ Finset.univ.gcd s.d :=
    Finset.dvd_gcd_iff.2 fun i _ => by rw [hs]; fin_cases i <;> simp
  rw [s.gcd_d ⟨0⟩] at h2
  omega

/-- With `I₀ = {0}`, `d = (1, 1)`, `(e₀, e₁) = ½` is not allowed (`ε₀₁` must be integral). -/
theorem latticeSeed_not_integral : ¬ ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.frozen = {0} ∧ s.d = ![1, 1] ∧ s.form (s.basis 0) (s.basis 1) = 1 / 2 := by
  rintro ⟨s, hf, hd, hv⟩
  obtain ⟨n, hn⟩ := s.integral 0 1 (by simp [hf])
  rw [hv, hd] at hn
  have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num
  have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- On `I₀ × I₀` the form need not be integral: `I₀ = I`, `d = (1, 1)`, `(e₀, e₁) = ½` is a
seed, although `ε₀₁ = ½` is no integer. -/
theorem latticeSeed_frozen : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.frozen = Set.univ ∧ s.d = ![1, 1] ∧ s.form (s.basis 0) (s.basis 1) = 1 / 2 :=
  ⟨fr.toLatticeSeed, rfl, rfl, by rw [toLatticeSeed_form_basis]; norm_num [fr]⟩

/-- `B₂` with `d = (1, 2)` is a seed, while `A₂`'s `ε` with `d = (1, 2)` is not (`ε̂` not skew). -/
theorem seed_skew_b2 : (∃ s : Seed (Fin 2), s.ε = b2Int.map (↑) ∧ s.d = ![1, 2]) ∧
    ¬ ∃ s : Seed (Fin 2), s.ε = a2Int.map (↑) ∧ s.d = ![1, 2] := by
  refine ⟨⟨
    { frozen := ∅, ε := b2Int.map (↑), ε_int := (fun i j _ => ⟨b2Int i j, rfl⟩),
      d := ![1, 2], d_pos := (by decide), gcd_d := (fun _ => by decide),
      skew := (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [b2Int]) }, rfl, rfl⟩, ?_⟩
  rintro ⟨s, hε, hd⟩
  have h := s.skew 0 1
  rw [hε, hd] at h
  norm_num [a2Int] at h

/-- The empty seed (rank `0`, no multipliers) exists: the gcd condition is only imposed for
`I ≠ ∅`. -/
theorem seed_empty : Nonempty (LatticeSeed (Fin 0) (Fin 0 → ℤ)) :=
  ⟨Seed.toLatticeSeed
    { frozen := ∅, ε := 0, ε_int := (fun i => i.elim0), d := (fun _ => 1),
      d_pos := (fun _ => one_pos), gcd_d := (fun h => h.elim fun i => i.elim0),
      skew := (fun i => i.elim0) }⟩

/-- An entry between a frozen and an unfrozen vertex must be integral: `I₀ = {0}`, `ε₀₁ = ½` is
no seed. -/
theorem seed_not_integral : ¬ ∃ s : Seed (Fin 2), s.frozen = {0} ∧ s.ε 0 1 = 1 / 2 := by
  rintro ⟨s, hf, hv⟩
  obtain ⟨n, hn⟩ := s.ε_int 0 1 (by simp [hf])
  rw [hv] at hn
  have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num
  have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- Between frozen vertices the exchange function may be fractional. -/
theorem seed_frozen : ∃ s : Seed (Fin 2), s.frozen = Set.univ ∧ s.ε 0 1 = 1 / 2 :=
  ⟨fr, rfl, by norm_num [fr]⟩

/-- The multipliers are normalised: `(2, 2)` does not occur. -/
theorem seed_not_gcd : ¬ ∃ s : Seed (Fin 2), s.d = ![2, 2] := by
  rintro ⟨s, hs⟩
  have h2 : (2 : ℤ) ∣ Finset.univ.gcd s.d :=
    Finset.dvd_gcd_iff.2 fun i _ => by rw [hs]; fin_cases i <;> simp
  rw [s.gcd_d ⟨0⟩] at h2
  omega

/-- The multipliers need not be pairwise coprime: `(2, 2, 1)` occurs. -/
theorem seed_gcd_not_pairwise : ∃ s : Seed (Fin 3), s.d = ![2, 2, 1] :=
  ⟨⟨∅, 0, fun _ _ _ => ⟨0, by simp⟩, ![2, 2, 1], by decide, fun _ => by decide,
    fun _ _ => by simp⟩, rfl⟩

/-- No multiplier is zero or negative. -/
theorem seed_not_nonpos : ¬ ∃ (s : Seed (Fin 2)) (i : Fin 2), s.d i ≤ 0 := by
  rintro ⟨s, i, h⟩
  exact absurd (s.d_pos i) (not_lt.2 h)

/-- The empty seed exists. -/
theorem seed_exists_empty : Nonempty (Seed (Fin 0)) :=
  ⟨⟨∅, 0, fun i => i.elim0, fun _ => 1, fun _ => one_pos, fun h => h.elim fun i => i.elim0,
    fun i => i.elim0⟩⟩

/-- A seed with `I₀ = ∅` is a `ClusterAlgebra.Feed` with the same `d` and `ε`. -/
theorem seed_exists_feed {I : Type*} [Fintype I] (s : Seed I) (h : s.frozen = ∅) :
    ∃ f : ClusterAlgebra.Feed I, f.d = s.d ∧ ∀ i j, (f.ε i j : ℚ) = s.ε i j := by
  have hne (i j : I) : ¬(i ∈ s.frozen ∧ j ∈ s.frozen) := fun hij => by
    rw [h] at hij; exact hij.1
  have hε (i j : I) : ((s.ε_int i j (hne i j)).choose : ℚ) = s.ε i j :=
    (s.ε_int i j (hne i j)).choose_spec.symm
  refine ⟨{ ε := Matrix.of (fun i j => (s.ε_int i j (hne i j)).choose)
            d := s.d
            d_pos := s.d_pos
            skew := fun a b => ?_ }, rfl, fun i j => hε i j⟩
  have ha : (s.d a : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos a).ne'
  have hb : (s.d b : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos b).ne'
  have hs := s.skew a b
  field_simp at hs
  have : (((s.ε_int a b (hne a b)).choose * s.d a : ℤ) : ℚ) =
      ((-((s.ε_int b a (hne b a)).choose * s.d b) : ℤ) : ℚ) := by
    push_cast; rw [hε, hε]; linear_combination hs
  exact_mod_cast this

/-- A `ClusterAlgebra.Feed` whose multipliers have gcd `1` (for `I ≠ ∅`) is a seed with
`I₀ = ∅`, the same `d` and the same `ε`. -/
theorem feed_exists_seed {I : Type*} [Fintype I] (f : ClusterAlgebra.Feed I)
    (hg : Nonempty I → Finset.univ.gcd f.d = 1) :
    ∃ s : Seed I, s.frozen = ∅ ∧ s.d = f.d ∧ ∀ i j, s.ε i j = f.ε i j := by
  refine ⟨{ frozen := ∅
            ε := f.ε.map (↑)
            ε_int := fun i j _ => ⟨f.ε i j, rfl⟩
            d := f.d
            d_pos := f.d_pos
            gcd_d := hg
            skew := fun i j => ?_ }, rfl, rfl, fun _ _ => rfl⟩
  have hi : (f.d i : ℚ) ≠ 0 := by exact_mod_cast (f.d_pos i).ne'
  have hj : (f.d j : ℚ) ≠ 0 := by exact_mod_cast (f.d_pos j).ne'
  have hs : ((f.ε i j * f.d i : ℤ) : ℚ) = ((-(f.ε j i * f.d j) : ℤ) : ℚ) := by
    exact_mod_cast f.skew i j
  push_cast at hs
  simp only [Matrix.map_apply]
  field_simp
  linear_combination hs

/-- A lattice seed with `I₀ = ∅` is a `ClusterAlgebra.FeedLattice` with the same basis, `d` and
form. -/
theorem latticeSeed_exists_feedLattice {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (h : s.frozen = ∅) : ∃ L : ClusterAlgebra.FeedLattice I Λ,
      L.basis = s.basis ∧ L.d = s.d ∧ L.form = s.form :=
  ⟨{ basis := s.basis, d := s.d, d_pos := s.d_pos, form := s.form, form_skew := s.form_skew,
     integral := fun i j => (s.integral i j fun hij => by rw [h] at hij; exact hij.1).imp
       fun _ hn => by rw [mul_comm, hn] }, rfl, rfl, rfl⟩

/-- A `ClusterAlgebra.FeedLattice` whose multipliers have gcd `1` (for `I ≠ ∅`) is a lattice seed
with `I₀ = ∅` and the same basis, `d` and form. -/
theorem feedLattice_exists_latticeSeed {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (L : ClusterAlgebra.FeedLattice I Λ) (hg : Nonempty I → Finset.univ.gcd L.d = 1) :
    ∃ s : LatticeSeed I Λ, s.frozen = ∅ ∧ s.basis = L.basis ∧ s.d = L.d ∧ s.form = L.form :=
  ⟨{ basis := L.basis, frozen := ∅, d := L.d, d_pos := L.d_pos, gcd_d := hg, form := L.form,
     form_skew := L.form_skew,
     integral := fun i j _ => (L.integral i j).imp fun _ hn => by rw [mul_comm, hn] },
    rfl, rfl, rfl, rfl⟩

/-- The form of `A₂` is integral on the basis, so its quiver is defined. -/
theorem a2_hint (i j : Fin 2) : ∃ n : ℤ,
    a2.toLatticeSeed.form (a2.toLatticeSeed.basis i) (a2.toLatticeSeed.basis j) = n :=
  ⟨a2Int i j, by
    rw [toLatticeSeed_form_basis]; fin_cases i <;> fin_cases j <;> norm_num [a2, a2Int]⟩

/-- The quiver of `A₂`: one arrow `0 → 1`, none `1 → 0`. -/
theorem quiver_a2 : letI := a2.toLatticeSeed.quiver a2_hint
    Nat.card ((0 : Fin 2) ⟶ 1) = 1 ∧ Nat.card ((1 : Fin 2) ⟶ 0) = 0 := by
  have e01 : (a2_hint 0 1).choose = 1 := by
    have h : ((a2_hint 0 1).choose : ℚ) = 1 := by
      rw [← (a2_hint 0 1).choose_spec, toLatticeSeed_form_basis]; norm_num [a2, a2Int]
    exact_mod_cast h
  have e10 : (a2_hint 1 0).choose = -1 := by
    have h : ((a2_hint 1 0).choose : ℚ) = -1 := by
      rw [← (a2_hint 1 0).choose_spec, toLatticeSeed_form_basis]; norm_num [a2, a2Int]
    exact_mod_cast h
  show Nat.card (Fin (a2_hint 0 1).choose.toNat) = 1 ∧ Nat.card (Fin (a2_hint 1 0).choose.toNat) = 0
  rw [e01, e10, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Fintype.card_fin]
  exact ⟨rfl, rfl⟩

/-- A seed quiver has no loops. -/
theorem quiver_no_loops {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i : I) :
    letI := s.quiver hint; IsEmpty (i ⟶ i) := by
  have h0 : ((hint i i).choose : ℚ) = 0 := by
    rw [← (hint i i).choose_spec]; have := s.form_skew (s.basis i) (s.basis i); linarith
  have h : (hint i i).choose = 0 := by exact_mod_cast h0
  show IsEmpty (Fin (hint i i).choose.toNat)
  rw [h]
  exact ⟨fun x => x.elim0⟩

/-- The integer `(hint i j).choose` behind the quiver's arrows is `(e_i, e_j)`. -/
theorem quiver_hint_cast {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i j : I) :
    ((hint i j).choose : ℚ) = s.form (s.basis i) (s.basis j) :=
  (hint i j).choose_spec.symm

/-- `Hom i j` has `((hint i j).choose).toNat` elements. -/
theorem quiver_card_hom {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i j : I) :
    Nat.card (@Quiver.Hom I (s.quiver hint) i j) = (hint i j).choose.toNat := by
  show Nat.card (Fin (hint i j).choose.toNat) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The integers behind `Hom i j` and `Hom j i` are opposite, since `(∗,∗)` is skew. -/
theorem quiver_hint_swap {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i j : I) :
    (hint j i).choose = -(hint i j).choose := by
  have h : ((hint j i).choose : ℚ) = -((hint i j).choose : ℚ) := by
    rw [← (hint i j).choose_spec, ← (hint j i).choose_spec]
    exact s.form_skew _ _
  exact_mod_cast h

/-- FG's count: `i` and `j` are joined by `|(e_i, e_j)|` arrows in all,
`#(i ⟶ j) + #(j ⟶ i) = |(e_i, e_j)|`. -/
theorem quiver_card_add {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i j : I) :
    letI := s.quiver hint
    ((Nat.card (i ⟶ j) + Nat.card (j ⟶ i) : ℕ) : ℚ) = |s.form (s.basis i) (s.basis j)| := by
  show ((Nat.card (@Quiver.Hom I (s.quiver hint) i j) +
    Nat.card (@Quiver.Hom I (s.quiver hint) j i) : ℕ) : ℚ) = _
  rw [quiver_card_hom, quiver_card_hom, quiver_hint_swap s hint i j]
  have hc := (hint i j).choose_spec
  generalize (hint i j).choose = n at hc ⊢
  rw [hc, Int.toNat_add_toNat_neg_eq_natAbs, Nat.cast_natAbs, Int.cast_abs]

/-- All arrows between two vertices point the same way: `Hom i j` or `Hom j i` is empty. -/
theorem quiver_one_way {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i j : I) :
    letI := s.quiver hint
    IsEmpty (i ⟶ j) ∨ IsEmpty (j ⟶ i) := by
  show IsEmpty (Fin (hint i j).choose.toNat) ∨ IsEmpty (Fin (hint j i).choose.toNat)
  rw [quiver_hint_swap s hint i j]
  rcases le_total (hint i j).choose 0 with h | h
  · left; rw [Int.toNat_eq_zero.2 h]; exact Fin.isEmpty'
  · right; rw [Int.toNat_eq_zero.2 (by omega)]; exact Fin.isEmpty'

/-- The sign: there is an arrow `i → j` exactly when `(e_i, e_j) > 0`. -/
theorem quiver_nonempty_iff {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (hint : ∀ i j, ∃ n : ℤ, s.form (s.basis i) (s.basis j) = n) (i j : I) :
    letI := s.quiver hint
    Nonempty (i ⟶ j) ↔ 0 < s.form (s.basis i) (s.basis j) := by
  show Nonempty (Fin (hint i j).choose.toNat) ↔ _
  have hc := (hint i j).choose_spec
  generalize (hint i j).choose = n at hc ⊢
  rw [hc, Int.cast_pos, ← Fin.pos_iff_nonempty, Int.lt_toNat, Nat.cast_zero]

/-- The form of `B₂` (`d = (1, 2)`) is integral on the basis, `(e_i, e_j) = ε̂_ij`, so its quiver
is defined. -/
theorem b2_hint (i j : Fin 2) : ∃ n : ℤ,
    b2.toLatticeSeed.form (b2.toLatticeSeed.basis i) (b2.toLatticeSeed.basis j) = n :=
  ⟨a2Int i j, by
    rw [toLatticeSeed_form_basis]; fin_cases i <;> fin_cases j <;> norm_num [b2, b2Int, a2Int]⟩

/-- The quivers of `A₂` (`d = (1, 1)`) and `B₂` (`d = (1, 2)`) have the same arrows while the
multipliers differ: a seed is recovered from its quiver only with the labels `d`. -/
theorem quiver_a2_b2 : (∀ i j : Fin 2,
    Nat.card (@Quiver.Hom _ (a2.toLatticeSeed.quiver a2_hint) i j) =
      Nat.card (@Quiver.Hom _ (b2.toLatticeSeed.quiver b2_hint) i j)) ∧
    a2.toLatticeSeed.d ≠ b2.toLatticeSeed.d := by
  refine ⟨fun i j => ?_, fun h => ?_⟩
  · rw [quiver_card_hom, quiver_card_hom]
    congr 1
    have h : ((a2_hint i j).choose : ℚ) = (b2_hint i j).choose := by
      rw [quiver_hint_cast, quiver_hint_cast, toLatticeSeed_form_basis, toLatticeSeed_form_basis]
      fin_cases i <;> fin_cases j <;> norm_num [a2, b2, a2Int, b2Int]
    exact_mod_cast h
  · have h1 := congrFun h 1
    norm_num [Seed.toLatticeSeed, a2, b2] at h1

/-- The edge of the quiver's domain: `I₀ = ∅`, `d = (2, 2, 1)`, `ε₀₁ = 1 = −ε₁₀` (all other
`ε_ij = 0`) is a seed with `(e₀, e₁) = ½`, so, read literally for this seed, `|(e_i, e_j)|` is no number of arrows
and `hint` fails. -/
theorem quiver_hint_not_total : ∃ s : Seed (Fin 3), s.frozen = ∅ ∧ s.d = ![2, 2, 1] ∧
    s.ε 0 1 = 1 ∧ s.ε 1 0 = -1 ∧
    s.toLatticeSeed.form (s.toLatticeSeed.basis 0) (s.toLatticeSeed.basis 1) = 1 / 2 ∧
    ¬ ∀ i j, ∃ n : ℤ,
      s.toLatticeSeed.form (s.toLatticeSeed.basis i) (s.toLatticeSeed.basis j) = n := by
  refine ⟨⟨∅, !![0, 1, 0; -1, 0, 0; 0, 0, 0],
    fun i j _ => ⟨!![(0 : ℤ), 1, 0; -1, 0, 0; 0, 0, 0] i j, by
      fin_cases i <;> fin_cases j <;> norm_num⟩,
    ![2, 2, 1], by decide, fun _ => by decide,
    fun i j => by fin_cases i <;> fin_cases j <;> norm_num⟩,
    rfl, rfl, by norm_num, by norm_num, ?_, ?_⟩
  · rw [toLatticeSeed_form_basis]; norm_num
  · intro h
    obtain ⟨n, hn⟩ := h 0 1
    rw [toLatticeSeed_form_basis] at hn
    norm_num at hn
    have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num
    have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega

/-- `[e_i, e_j] = (e_i, e_j) d_j`. -/
theorem bracket_basis {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (i j : I) : s.bracket (s.basis i) (s.basis j) = s.form (s.basis i) (s.basis j) * s.d j := by
  rw [LatticeSeed.bracket, LinearMap.compl₂_apply, Basis.constr_basis, map_zsmul, zsmul_eq_mul,
    mul_comm]

/-- On the lattice seed of `(I, I₀, ε, d)`, `[e_i, e_j] = ε_ij`. -/
theorem toLatticeSeed_bracket {I : Type*} [Fintype I] [DecidableEq I] (s : Seed I) (i j : I) :
    s.toLatticeSeed.bracket (s.toLatticeSeed.basis i) (s.toLatticeSeed.basis j) = s.ε i j := by
  rw [bracket_basis, toLatticeSeed_form_basis]
  exact div_mul_cancel₀ _ (by exact_mod_cast (s.d_pos j).ne')

/-- For `B₂`, `(e₀, e₁) = 1` but `[e₀, e₁] = 2` and `[e₁, e₀] = −1`: `[∗,∗]` is not skew. -/
theorem bracket_b2 :
    b2.toLatticeSeed.form (b2.toLatticeSeed.basis 0) (b2.toLatticeSeed.basis 1) = 1 ∧
      b2.toLatticeSeed.bracket (b2.toLatticeSeed.basis 0) (b2.toLatticeSeed.basis 1) = 2 ∧
      b2.toLatticeSeed.bracket (b2.toLatticeSeed.basis 1) (b2.toLatticeSeed.basis 0) = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [toLatticeSeed_form_basis]; norm_num [b2, b2Int]
  · rw [bracket_basis, toLatticeSeed_form_basis]; norm_num [b2, b2Int, Seed.toLatticeSeed]
  · rw [bracket_basis, toLatticeSeed_form_basis]; norm_num [b2, b2Int, Seed.toLatticeSeed]

/-- `(1, −1, 1)` lies in the left kernel of `k3` (`∑_i α_i ε_ij = 0`), though not in its right
kernel (`∑_j ε_0j α_j = 1`). -/
theorem leftKernel_k3 : (![1, -1, 1] : Fin 3 → ℤ) ∈ k3.toLatticeSeed.leftKernel := by
  have hv : (![1, -1, 1] : Fin 3 → ℤ) = k3.toLatticeSeed.basis 0 - k3.toLatticeSeed.basis 1 +
      k3.toLatticeSeed.basis 2 := by
    ext i; fin_cases i <;> simp [Seed.toLatticeSeed]
  rw [LatticeSeed.leftKernel, LinearMap.mem_ker, hv]
  refine k3.toLatticeSeed.basis.ext fun j => ?_
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, toLatticeSeed_bracket,
    LinearMap.zero_apply]
  have key : ∀ j, k3Int 0 j - k3Int 1 j + k3Int 2 j = 0 := by decide
  show (k3Int 0 j : ℚ) - k3Int 1 j + k3Int 2 j = 0
  exact_mod_cast key j

/-- `A₂` is non-degenerate: `e₀` is not in the left kernel. -/
theorem leftKernel_a2 : a2.toLatticeSeed.basis 0 ∉ a2.toLatticeSeed.leftKernel := by
  intro h
  rw [LatticeSeed.leftKernel, LinearMap.mem_ker] at h
  have := LinearMap.congr_fun h (a2.toLatticeSeed.basis 1)
  rw [toLatticeSeed_bracket, LinearMap.zero_apply] at this
  norm_num [a2, a2Int] at this

/-- `f_i(e_j) = δ_ij d_i⁻¹`. -/
theorem quasidual_basis {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i j : I) :
    s.quasidual i (s.basis j) = if j = i then (s.d i : ℚ)⁻¹ else 0 := by
  simp only [LatticeSeed.quasidual, LinearMap.smul_apply, LinearMap.comp_apply,
    Algebra.linearMap_apply, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

/-- For `B₂` (`d = (1, 2)`): `f₁(e₁) = ½`, `f₁(e₀) = 0` and `f₀(e₀) = 1`. -/
theorem quasidual_b2 :
    b2.toLatticeSeed.quasidual 1 (b2.toLatticeSeed.basis 1) = 1 / 2 ∧
      b2.toLatticeSeed.quasidual 1 (b2.toLatticeSeed.basis 0) = 0 ∧
      b2.toLatticeSeed.quasidual 0 (b2.toLatticeSeed.basis 0) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [quasidual_basis] <;> norm_num [b2, Seed.toLatticeSeed]

/-- `Λ°` of `B₂` contains `f₁`, with `f₁(e₁) = ½ ∉ ℤ`: `Λ° ⊋ Hom(Λ, ℤ)`. -/
theorem quasidualLattice_b2 : ∃ φ ∈ b2.toLatticeSeed.quasidualLattice,
    φ (b2.toLatticeSeed.basis 1) = 1 / 2 :=
  ⟨b2.toLatticeSeed.quasidual 1, Submodule.subset_span ⟨1, rfl⟩, by
    rw [quasidual_basis]; norm_num [b2, Seed.toLatticeSeed]⟩

/-- `Hom(Λ, ℤ) ⊆ Λ°`: `e_i* = d_i f_i`. -/
theorem dual_mem_quasidualLattice {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i : I) :
    Algebra.linearMap ℤ ℚ ∘ₗ s.basis.coord i ∈ s.quasidualLattice := by
  have hd : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
  have : Algebra.linearMap ℤ ℚ ∘ₗ s.basis.coord i = s.d i • s.quasidual i := by
    ext x; simp [LatticeSeed.quasidual, hd]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `Λ°` is the lattice of the functionals with `φ(e_j) ∈ d_j⁻¹ ℤ` for every `j`. -/
theorem mem_quasidualLattice_iff {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*}
    [AddCommGroup Λ] (s : LatticeSeed I Λ) (φ : Λ →ₗ[ℤ] ℚ) :
    φ ∈ s.quasidualLattice ↔ ∀ j, ∃ n : ℤ, φ (s.basis j) = n / s.d j := by
  constructor
  · intro hφ j
    rw [LatticeSeed.quasidualLattice] at hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [quasidual_basis]
      split_ifs with h
      · exact ⟨1, by rw [h]; simp [one_div]⟩
      · exact ⟨0, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb]; push_cast; ring⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [LinearMap.smul_apply, ha]; push_cast; simp [mul_div_assoc]⟩
  · intro h
    choose n hn using h
    have hφ : φ = ∑ j, n j • s.quasidual j := by
      refine s.basis.ext fun k => ?_
      rw [hn k, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, quasidual_basis, zsmul_eq_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [div_eq_mul_inv]
    rw [hφ]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- `Λ°` is a lattice and not a rational vector space: for `B₂` (`d = (1, 2)`) the functional
`½ f₀ = ½ e₀*` is not in `Λ°`, while `f₁ = ½ e₁*` is. -/
theorem half_quasidual_notMem_quasidualLattice_b2 :
    (2 : ℚ)⁻¹ • b2.toLatticeSeed.quasidual 0 ∉ b2.toLatticeSeed.quasidualLattice ∧
      (2 : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ ∘ₗ b2.toLatticeSeed.basis.coord 1) ∈
        b2.toLatticeSeed.quasidualLattice := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (mem_quasidualLattice_iff _ _).1 h 0
    rw [LinearMap.smul_apply, quasidual_basis, if_pos rfl] at hn
    have h1 : (b2.toLatticeSeed.d 0 : ℚ) = 1 := by norm_num [b2, Seed.toLatticeSeed]
    rw [h1, smul_eq_mul, inv_one, mul_one, div_one] at hn
    have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num
    have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  · have h : (2 : ℚ)⁻¹ • (Algebra.linearMap ℤ ℚ ∘ₗ b2.toLatticeSeed.basis.coord 1) =
        b2.toLatticeSeed.quasidual 1 := by
      rw [LatticeSeed.quasidual]
      norm_num [b2, Seed.toLatticeSeed]
    rw [h]
    exact Submodule.subset_span ⟨1, rfl⟩

/-- The quasidual basis consists of the `f_i`. -/
theorem quasidualBasis_apply {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i : I) : (s.quasidualBasis i : Λ →ₗ[ℤ] ℚ) = s.quasidual i :=
  congrArg Subtype.val (Basis.span_apply _ i)

/-- For `B₂` (`d = (1, 2)`) the second vector of the quasidual basis takes the value `½` on `e₁`
and the first the value `1` on `e₀`. -/
theorem quasidualBasis_b2 :
    (b2.toLatticeSeed.quasidualBasis 1 : (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (b2.toLatticeSeed.basis 1) = 1 / 2 ∧
      (b2.toLatticeSeed.quasidualBasis 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℚ) (b2.toLatticeSeed.basis 0) = 1 := by
  constructor <;> rw [quasidualBasis_apply, quasidual_basis] <;> norm_num [b2, Seed.toLatticeSeed]

/-- With the same basis and multipliers, `f_i` is `ClusterAlgebra.FeedLattice.quasidual`. -/
theorem quasidual_eq_feedLattice_quasidual {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (L : ClusterAlgebra.FeedLattice I Λ) (hb : L.basis = s.basis)
    (hd : L.d = s.d) : s.quasidual = L.quasidual := by
  funext i
  rw [LatticeSeed.quasidual, ClusterAlgebra.FeedLattice.quasidual, hb, hd]

/-- With the same basis and multipliers, `Λ°` is `ClusterAlgebra.FeedLattice.dualLattice`. -/
theorem quasidualLattice_eq_dualLattice {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (L : ClusterAlgebra.FeedLattice I Λ) (hb : L.basis = s.basis)
    (hd : L.d = s.d) : s.quasidualLattice = L.dualLattice := by
  rw [LatticeSeed.quasidualLattice, ClusterAlgebra.FeedLattice.dualLattice,
    quasidual_eq_feedLattice_quasidual s L hb hd]

/-- `δ(e_i) = e_i∨` pairs with `f_j` as `d_i e_i` does: `e_i∨(f_j) = f_j(d_i e_i)`. -/
theorem delta_basis_apply {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i j : I) :
    ((s.delta (s.basis i) (s.quasidualBasis j) : ℤ) : ℚ) = s.quasidual j (s.d i • s.basis i) := by
  rw [LatticeSeed.delta, Basis.equiv_apply, Equiv.refl_apply, Basis.dualBasis_apply_self, map_zsmul,
    quasidual_basis]
  by_cases h : i = j
  · subst h
    have hd : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
    simp [hd]
  · simp [h, Ne.symm h]

/-- Lemma 1.11 for `B₂`: `[e_i∨, e_j∨]_{Λ∨} = ε∨_ij`, the exchange function of the Langlands
dual. -/
theorem dualBracket_b2 (i j : Fin 2) :
    b2.toLatticeSeed.dualBracket (b2.toLatticeSeed.delta (b2.toLatticeSeed.basis i))
      (b2.toLatticeSeed.delta (b2.toLatticeSeed.basis j)) = b2.langlandsDual.ε i j := by
  simp only [LatticeSeed.dualBracket, LinearMap.neg_apply, LinearMap.compl₁₂_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.flip_apply, toLatticeSeed_bracket]
  fin_cases i <;> fin_cases j <;>
    norm_num [b2, b2Int, Seed.langlandsDual, Seed.chiralDual, Seed.transpose]

/-- The exchange exponents of `B₂` are its `ε_ki`. -/
theorem b2_exchangeExponent (k i : Fin 2) (hk : ∀ i, ∃ n : ℤ, b2.ε k i = n) :
    b2.exchangeExponent k hk i = b2Int k i := by
  have h := b2.exchangeExponent_cast k hk i
  have h' : b2.ε k i = (b2Int k i : ℚ) := rfl
  exact_mod_cast h.trans h'

/-- An exchange exponent is the only integer equal to `ε k i`, whatever the proof that the row is
integral. -/
theorem exchangeExponent_eq_iff {I : Type*} [Fintype I] (s : Seed I) (k : I)
    (hk : ∀ i, ∃ n : ℤ, s.ε k i = n) (i : I) (n : ℤ) :
    s.exchangeExponent k hk i = n ↔ s.ε k i = n := by
  rw [← s.exchangeExponent_cast k hk i, Int.cast_inj]

/-- FG (25), for every `k` with an integral row: `A⁺_k / A⁻_k = ∏_j A_j^{ε_kj}`. -/
theorem aPlus_div_aMinus {I : Type*} [Fintype I] (s : Seed I) (k : I)
    (hk : ∀ i, ∃ n : ℤ, s.ε k i = n) {G : Type*} [CommGroup G] (A : I → G) :
    s.aPlus k hk A / s.aMinus k hk A = ∏ j, A j ^ s.exchangeExponent k hk j := by
  rw [Seed.aPlus, Seed.aMinus, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_natCast, ← zpow_sub, Int.toNat_sub_toNat_neg]

/-- The direction of a mutation is a special case: for an unfrozen `k` the identity (25) needs no
further hypothesis. -/
theorem aPlus_div_aMinus_of_notMem {I : Type*} [Fintype I] (s : Seed I) (k : I)
    (hk : k ∉ s.frozen) {G : Type*} [CommGroup G] (A : I → G) :
    s.aPlus k (Seed.integral_row hk) A / s.aMinus k (Seed.integral_row hk) A =
      ∏ j, A j ^ ⌊s.ε k j⌋ := by
  rw [aPlus_div_aMinus]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← s.exchangeExponent_cast k (Seed.integral_row hk) j, Int.floor_intCast]

/-- A frozen vertex with an integral row has `A⁺` and `A⁻` too: with `I₀ = I` and the `ε` of `B₂`,
`A⁺₀ = A₁² = 9` and `A⁻₁ = A₀ = 2` at `A = (2, 3)`. -/
theorem aPlus_aMinus_frozen : ∃ (s : Seed (Fin 2)) (h0 : ∀ i, ∃ n : ℤ, s.ε 0 i = n)
    (h1 : ∀ i, ∃ n : ℤ, s.ε 1 i = n), s.frozen = Set.univ ∧
      s.aPlus 0 h0 ![(2 : ℚ), 3] = 9 ∧ s.aMinus 1 h1 ![(2 : ℚ), 3] = 2 := by
  refine ⟨⟨Set.univ, b2Int.map (↑), fun i j _ => ⟨b2Int i j, rfl⟩, ![1, 2], by decide,
    fun _ => by decide, fun i j => by fin_cases i <;> fin_cases j <;> norm_num [b2Int]⟩,
    fun i => ⟨b2Int 0 i, rfl⟩, fun i => ⟨b2Int 1 i, rfl⟩, rfl, ?_, ?_⟩
  · simp only [Seed.aPlus, Fin.prod_univ_two]
    rw [(exchangeExponent_eq_iff _ 0 _ 0 0).2 (by norm_num [b2Int]),
      (exchangeExponent_eq_iff _ 0 _ 1 2).2 (by norm_num [b2Int])]
    norm_num [show Int.toNat 2 = 2 from rfl]
  · simp only [Seed.aMinus, Fin.prod_univ_two]
    rw [(exchangeExponent_eq_iff _ 1 _ 0 (-1)).2 (by norm_num [b2Int]),
      (exchangeExponent_eq_iff _ 1 _ 1 0).2 (by norm_num [b2Int])]
    norm_num

/-- A frozen vertex need not have an integral row: `fr` has `ε₀₁ = ½`, so `A⁺₀` is not defined. -/
theorem fr_no_integral_row : ¬ ∀ i, ∃ n : ℤ, fr.ε 0 i = n := by
  intro h
  obtain ⟨n, hn⟩ := h 1
  have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num [fr]
  have : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- For `B₂` at `A = (2, 3)`: `A⁺₀ = A₁² = 9`, `A⁻₀ = 1`, `A⁺₁ = 1`, `A⁻₁ = A₀ = 2`. -/
theorem aPlus_aMinus_b2 :
    b2.aPlus 0 (Seed.integral_row (by simp [b2])) ![(2 : ℚ), 3] = 9 ∧ b2.aMinus 0 (Seed.integral_row (by simp [b2])) ![(2 : ℚ), 3] = 1 ∧
      b2.aPlus 1 (Seed.integral_row (by simp [b2])) ![(2 : ℚ), 3] = 1 ∧
      b2.aMinus 1 (Seed.integral_row (by simp [b2])) ![(2 : ℚ), 3] = 2 := by
  have t1 : (-1 : ℤ).toNat = 0 := rfl
  have t2 : (-2 : ℤ).toNat = 0 := rfl
  have t3 : (2 : ℤ).toNat = 2 := rfl
  simp only [Seed.aPlus, Seed.aMinus, Fin.prod_univ_two, b2_exchangeExponent, b2Int]
  norm_num [t1, t2, t3]

/-- The Langlands dual of `B₂` (`d = (1, 2)`) is `ε∨ = [[0,1],[-2,0]]`, `d∨ = (2, 1)`. -/
theorem langlandsDual_b2 : b2.langlandsDual.d = ![2, 1] ∧ b2.langlandsDual.ε = !![0, 1; -2, 0] := by
  refine ⟨funext fun i => ?_, ?_⟩
  · fin_cases i <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Seed.langlandsDual, Seed.chiralDual, Seed.transpose, b2, b2Int]

/-- Langlands duality is involutive on `B₂`. -/
theorem langlandsDual_langlandsDual_b2 : b2.langlandsDual.langlandsDual = b2 := by
  refine Seed.ext rfl ?_ (funext fun i => ?_)
  · ext i j; simp [Seed.langlandsDual, Seed.chiralDual, Seed.transpose]
  · fin_cases i <;> decide

/-- Langlands duality is an involution, `(i^∨)^∨ = i`: the exchange function is transposed and
negated twice, and since the multipliers have greatest common divisor `1`, the least common
multiple of the dual multipliers `D / d_i` is again `D`. -/
theorem langlandsDual_langlandsDual {I : Type*} [Fintype I] (s : Seed I) :
    s.langlandsDual.langlandsDual = s := by
  refine Seed.ext rfl ?_ (funext fun i => ?_)
  · ext i j; simp [Seed.langlandsDual, Seed.chiralDual, Seed.transpose]
  · set D := Finset.univ.lcm s.d with hD
    have hdvd (j : I) : s.d j ∣ D := Finset.dvd_lcm (Finset.mem_univ j)
    have hd (j : I) : s.langlandsDual.d j = D / s.d j := rfl
    have hdd : s.langlandsDual.langlandsDual.d i =
        Finset.univ.lcm s.langlandsDual.d / s.langlandsDual.d i := rfl
    have hlcm : Finset.univ.lcm s.langlandsDual.d = D := by
      refine dvd_antisymm_of_normalize_eq Finset.normalize_lcm Finset.normalize_lcm
        (Finset.lcm_dvd fun j _ => ?_) ?_
      · rw [hd]; exact Int.ediv_dvd_of_dvd (hdvd j)
      · have h1 : D ∣ Finset.univ.gcd fun j => Finset.univ.lcm s.langlandsDual.d * s.d j :=
          Finset.dvd_gcd fun j _ => by
            have h2 : s.langlandsDual.d j ∣ Finset.univ.lcm s.langlandsDual.d :=
              Finset.dvd_lcm (Finset.mem_univ j)
            have h3 : D = s.langlandsDual.d j * s.d j := by
              rw [hd, Int.ediv_mul_cancel (hdvd j)]
            rw [h3]; exact mul_dvd_mul_right h2 _
        rw [Finset.gcd_mul_left, s.gcd_d ⟨i⟩, mul_one] at h1
        exact (dvd_normalize_iff).1 h1
    have hi : s.d i ≠ 0 := (s.d_pos i).ne'
    rw [hdd, hlcm, hd]
    obtain ⟨k, hk⟩ := hdvd i
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : (0 : ℤ) < D / s.d i := by rw [← hd]; exact s.langlandsDual.d_pos i
      rw [hk, mul_zero] at this
      simp at this
    rw [hk, Int.mul_ediv_cancel_left _ hi, Int.mul_ediv_cancel _ hk0]

/-- The transposed and chiral dual seeds of `B₂`. -/
theorem transpose_chiralDual_b2 : b2.transpose.d = ![2, 1] ∧ b2.transpose.ε 0 1 = -1 ∧
    b2.chiralDual.d = ![1, 2] ∧ b2.chiralDual.ε 0 1 = -2 := by
  refine ⟨funext fun i => ?_, ?_, rfl, ?_⟩
  · fin_cases i <;> decide
  · norm_num [Seed.transpose, b2, b2Int]
  · norm_num [Seed.chiralDual, b2, b2Int]

/-- The chiral dual is involutive. -/
theorem chiralDual_chiralDual {I : Type*} [Fintype I] (s : Seed I) : s.chiralDual.chiralDual = s :=
  Seed.ext rfl (neg_neg s.ε) rfl

/-- A family of positive rationals on a finite set is a positive multiple of a family of positive
integers: clear the denominators by their product. -/
theorem exists_int_pos_of_rat_pos {I : Type*} [Fintype I] (q : I → ℚ) (hq : ∀ i, 0 < q i) :
    ∃ (n : I → ℤ) (c : ℚ), 0 < c ∧ (∀ i, 0 < n i) ∧ ∀ i, (n i : ℚ) = c * q i := by
  classical
  refine ⟨fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ),
    ∏ j, ((q j).den : ℚ), Finset.prod_pos fun j _ => by exact_mod_cast (q j).den_pos,
    fun i => mul_pos (Rat.num_pos.2 (hq i))
      (Finset.prod_pos fun j _ => by exact_mod_cast (q j).den_pos), fun i => ?_⟩
  push_cast
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((q j).den : ℚ)) (Finset.mem_univ i),
    ← Rat.mul_den_eq_num]
  ring

/-- The printed Definition 1.6 with positive rational multipliers `q` names exactly one seed: the
one with the same `I₀` and `ε` whose integer multipliers of gcd `1` are a positive multiple of `q`.
Needs `I ≠ ∅`. -/
theorem Seed.existsUnique_of_rat {I : Type*} [Fintype I] [Nonempty I] (F : Set I)
    (ε : Matrix I I ℚ) (q : I → ℚ) (hq : ∀ i, 0 < q i)
    (hε : ∀ i j, ¬(i ∈ F ∧ j ∈ F) → ∃ n : ℤ, ε i j = n)
    (hs : ∀ i j, ε i j / q j = -(ε j i / q i)) :
    ∃! s : Seed I, s.frozen = F ∧ s.ε = ε ∧ ∃ c : ℚ, 0 < c ∧ ∀ i, (s.d i : ℚ) = c * q i := by
  classical
  obtain ⟨n, c, hc, hn, hnq⟩ := exists_int_pos_of_rat_pos q hq
  obtain ⟨d, hd, hg⟩ := Finset.extract_gcd n (Finset.univ_nonempty (α := I))
  have hg0 : 0 ≤ Finset.univ.gcd n := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have hgpos : 0 < Finset.univ.gcd n := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rcases hg0.lt_or_eq with h | h
    · exact h
    · have := hd i (Finset.mem_univ i)
      rw [← h, zero_mul] at this
      exact absurd this (hn i).ne'
  have hdpos (i : I) : 0 < d i :=
    pos_of_mul_pos_right (by rw [← hd i (Finset.mem_univ i)]; exact hn i) hgpos.le
  have hg' : ((Finset.univ.gcd n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hdq (i : I) : (d i : ℚ) = c / (Finset.univ.gcd n : ℤ) * q i := by
    have h := hnq i
    rw [hd i (Finset.mem_univ i)] at h
    push_cast at h
    rw [div_mul_eq_mul_div, eq_div_iff hg', ← h]
    ring
  refine ⟨
    { frozen := F, ε := ε, ε_int := hε, d := d, d_pos := hdpos, gcd_d := (fun _ => hg),
      skew := (fun i j => ?_) },
    ⟨rfl, rfl, c / (Finset.univ.gcd n : ℤ), div_pos hc (by exact_mod_cast hgpos), hdq⟩, ?_⟩
  · show ε i j / (d j : ℚ) = -(ε j i / (d i : ℚ))
    rw [hdq i, hdq j, mul_comm _ (q j), mul_comm _ (q i), ← div_div, ← div_div, hs i j, neg_div]
  · rintro s ⟨hF, hε', c', -, hd'⟩
    have hcross (i j : I) : s.d i * d j = d i * s.d j := by
      have h : (s.d i : ℚ) * d j = d i * s.d j := by rw [hd' i, hd' j, hdq i, hdq j]; ring
      exact_mod_cast h
    have h1 (i : I) : s.d i ∣ d i := by
      have h : s.d i ∣ Finset.univ.gcd fun j => d i * s.d j :=
        Finset.dvd_gcd_iff.2 fun j _ => ⟨d j, (hcross i j).symm⟩
      rwa [Finset.gcd_mul_left, s.gcd_d ‹_›, mul_one, Int.normalize_of_nonneg (hdpos i).le] at h
    have h2 (i : I) : d i ∣ s.d i := by
      have h : d i ∣ Finset.univ.gcd fun j => s.d i * d j :=
        Finset.dvd_gcd_iff.2 fun j _ => ⟨s.d j, hcross i j⟩
      rwa [Finset.gcd_mul_left, hg, mul_one, Int.normalize_of_nonneg (s.d_pos i).le] at h
    exact Seed.ext hF hε'
      (funext fun i => Int.dvd_antisymm (s.d_pos i).le (hdpos i).le (h1 i) (h2 i))

/-- The `ε` of `B₂` with the printed rational multipliers `(1/3, 2/3)` gives the seed `b2`: a seed
with `I₀ = ∅`, that `ε` and `d` a positive multiple of `(1/3, 2/3)` has `d = (1, 2)`. -/
theorem existsUnique_of_rat_b2 (s : Seed (Fin 2)) (hF : s.frozen = ∅) (hε : s.ε = b2Int.map (↑))
    (hd : ∃ c : ℚ, 0 < c ∧ ∀ i, (s.d i : ℚ) = c * ![1 / 3, 2 / 3] i) : s.d = ![1, 2] := by
  obtain ⟨t, -, ht⟩ := Seed.existsUnique_of_rat (∅ : Set (Fin 2)) (b2Int.map (↑)) ![1 / 3, 2 / 3]
    (fun i => by fin_cases i <;> norm_num) (fun i j _ => ⟨b2Int i j, rfl⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [b2Int])
  have hs := ht s ⟨hF, hε, hd⟩
  have hb := ht b2 ⟨rfl, rfl, 3, by norm_num, fun i => by fin_cases i <;> norm_num [b2]⟩
  rw [hs, ← hb]
  rfl

/-- Scaling the rational multipliers by `c > 0` keeps `ε̂` skew, and divides `ε̂` by `c`. -/
theorem skew_rat_scale {I : Type*} (ε : Matrix I I ℚ) (q : I → ℚ) (c : ℚ) (hc : 0 < c) :
    ((∀ i j, ε i j / (c * q j) = -(ε j i / (c * q i))) ↔
      ∀ i j, ε i j / q j = -(ε j i / q i)) ∧
      ∀ i j, ε i j / (c * q j) = ε i j / q j / c := by
  have h (i j : I) : ε i j / (c * q j) = ε i j / q j / c := by rw [div_div, mul_comm c]
  refine ⟨⟨fun H i j => ?_, fun H i j => ?_⟩, h⟩
  · have h' := H i j
    rw [h, h, ← neg_div] at h'
    exact (div_left_inj' hc.ne').1 h'
  · rw [h, h, H i j, neg_div]

/-- Definition 1.4 → 1.6 → 1.4 keeps `I₀`, `d` and the form on the basis; the lattice becomes
`ℤ[I]` with its standard basis. -/
theorem LatticeSeed.toLatticeSeed_toSeed_form {I : Type*} [Fintype I] [DecidableEq I]
    {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ) :
    s.toSeed.toLatticeSeed.frozen = s.frozen ∧ s.toSeed.toLatticeSeed.d = s.d ∧
      ∀ i j, s.toSeed.toLatticeSeed.form (s.toSeed.toLatticeSeed.basis i)
        (s.toSeed.toLatticeSeed.basis j) = s.form (s.basis i) (s.basis j) := by
  refine ⟨rfl, rfl, fun i j => ?_⟩
  rw [toLatticeSeed_form_basis]
  show s.form (s.basis i) (s.basis j) * s.d j / s.d j = _
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (s.d_pos j).ne')

/-- The multipliers need not be equal: `B₂` is a seed with `d = (1, 2)` and `(e₀, e₁) = 1`. -/
theorem latticeSeed_multipliers : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.d = ![1, 2] ∧ s.form (s.basis 0) (s.basis 1) = 1 :=
  ⟨b2.toLatticeSeed, rfl, by rw [toLatticeSeed_form_basis]; norm_num [b2, b2Int]⟩

/-- The form may be degenerate: the zero form on `ℤ²` with `d = (1, 1)` is a seed. -/
theorem latticeSeed_degenerate : ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ), s.form = 0 :=
  ⟨{ basis := Pi.basisFun ℤ (Fin 2), frozen := ∅, d := ![1, 1], d_pos := (by decide),
     gcd_d := (fun _ => by decide), form := 0, form_skew := (fun _ _ => by simp),
     integral := (fun _ _ _ => ⟨0, by simp⟩) }, rfl⟩

/-- The multipliers have greatest common divisor `1`, but need not be pairwise coprime:
`d = (2, 2, 1)` occurs. -/
theorem latticeSeed_gcd_not_pairwise : ∃ s : LatticeSeed (Fin 3) (Fin 3 → ℤ), s.d = ![2, 2, 1] :=
  ⟨{ basis := Pi.basisFun ℤ (Fin 3), frozen := ∅, d := ![2, 2, 1], d_pos := (by decide),
     gcd_d := (fun _ => by decide), form := 0, form_skew := (fun _ _ => by simp),
     integral := (fun _ _ _ => ⟨0, by simp⟩) }, rfl⟩

/-- A multiplier is never zero or negative. -/
theorem latticeSeed_not_nonpos {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] :
    ¬ ∃ (s : LatticeSeed I Λ) (i : I), s.d i ≤ 0 := by
  rintro ⟨s, i, h⟩
  exact absurd (s.d_pos i) (not_lt.2 h)

/-- The form is alternating: `(x, x) = 0`. -/
theorem latticeSeed_form_self {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (x : Λ) : s.form x x = 0 := by
  have := s.form_skew x x
  linarith

/-- A symmetric form with `(e₀, e₁) = (e₁, e₀) = 1` is not the form of a seed. -/
theorem latticeSeed_not_symmetric : ¬ ∃ s : LatticeSeed (Fin 2) (Fin 2 → ℤ),
    s.form (s.basis 0) (s.basis 1) = 1 ∧ s.form (s.basis 1) (s.basis 0) = 1 := by
  rintro ⟨s, h01, h10⟩
  have := s.form_skew (s.basis 0) (s.basis 1)
  rw [h01, h10] at this
  norm_num at this

/-- The lattice of a seed has rank `|I|`. -/
theorem latticeSeed_finrank {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) : Module.finrank ℤ Λ = Fintype.card I :=
  Module.finrank_eq_card_basis s.basis

/-- The bracket is the only bilinear form with the values `[e_i, e_j] = (e_i, e_j) d_j` on pairs of
basis vectors. -/
theorem bracket_unique {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)
    (B : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℚ)
    (h : ∀ i j, B (s.basis i) (s.basis j) = s.form (s.basis i) (s.basis j) * s.d j) :
    B = s.bracket :=
  s.basis.ext fun i => s.basis.ext fun j => by rw [h, bracket_basis]

/-- `[e_i, e_j] = ε_ij`, the exchange function of the seed in coordinate form. -/
theorem bracket_toSeed {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (i j : I) : s.bracket (s.basis i) (s.basis j) = s.toSeed.ε i j :=
  bracket_basis s i j

/-- When every multiplier is `1` the bracket is the form itself, so it is skew-symmetric. -/
theorem bracket_eq_form_of_d_eq_one {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (h : ∀ i, s.d i = 1) : s.bracket = s.form :=
  s.basis.ext fun i => s.basis.ext fun j => by rw [bracket_basis, h, Int.cast_one, mul_one]

/-- The bracket scales the second argument only: `[x, e_j] = (x, e_j) d_j` for every `x`. -/
theorem bracket_basis_right {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    (s : LatticeSeed I Λ) (x : Λ) (j : I) :
    s.bracket x (s.basis j) = s.form x (s.basis j) * s.d j := by
  rw [LatticeSeed.bracket, LinearMap.compl₂_apply, Basis.constr_basis, map_zsmul, zsmul_eq_mul,
    mul_comm]

/-- A value off the basis for `B₂`: `[e₀ + e₁, e₀ − e₁ − e₁] = −2 [e₀, e₁] + [e₁, e₀] = −5`. -/
theorem bracket_b2_value :
    b2.toLatticeSeed.bracket (b2.toLatticeSeed.basis 0 + b2.toLatticeSeed.basis 1)
      (b2.toLatticeSeed.basis 0 - b2.toLatticeSeed.basis 1 - b2.toLatticeSeed.basis 1) = -5 := by
  simp only [map_add, map_sub, LinearMap.add_apply, toLatticeSeed_bracket]
  norm_num [b2, b2Int]

/-- The bracket is in general neither symmetric nor skew-symmetric: for `B₂`, `[e₀, e₁] = 2` and
`[e₁, e₀] = −1`. -/
theorem bracket_not_symmetric :
    (¬ ∀ x y, b2.toLatticeSeed.bracket x y = b2.toLatticeSeed.bracket y x) ∧
      ¬ ∀ x y, b2.toLatticeSeed.bracket x y = -b2.toLatticeSeed.bracket y x := by
  obtain ⟨-, h01, h10⟩ := bracket_b2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (b2.toLatticeSeed.basis 0) (b2.toLatticeSeed.basis 1)
    rw [h01, h10] at this
    norm_num at this
  · have := h (b2.toLatticeSeed.basis 0) (b2.toLatticeSeed.basis 1)
    rw [h01, h10] at this
    norm_num at this

/-- Positive rational multipliers are no more general: rescaling them by one positive rational
makes them integers with greatest common divisor `1`, and the exchange function stays. -/
theorem exists_seed_of_rat_multipliers {I : Type*} [Fintype I] (frozen : Set I)
    (ε : Matrix I I ℚ) (hε : ∀ i j, ¬(i ∈ frozen ∧ j ∈ frozen) → ∃ n : ℤ, ε i j = n)
    (d : I → ℚ) (hd : ∀ i, 0 < d i) (hskew : ∀ i j, ε i j / d j = -(ε j i / d i)) :
    ∃ (c : ℚ) (s : Seed I), 0 < c ∧ s.frozen = frozen ∧ s.ε = ε ∧ ∀ i, (s.d i : ℚ) = c * d i := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨1, ⟨frozen, ε, hε, fun i => isEmptyElim i, fun i => isEmptyElim i,
      fun ⟨i⟩ => isEmptyElim i, fun i => isEmptyElim i⟩, one_pos, rfl, rfl, fun i => isEmptyElim i⟩
  obtain ⟨D, hD, hDi⟩ : ∃ D : ℕ, 0 < D ∧ ∀ i, (d i).den ∣ D :=
    ⟨∏ i, (d i).den, Finset.prod_pos fun i _ => (d i).den_pos,
      fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  choose q hq using hDi
  let e : I → ℤ := fun i => (d i).num * q i
  have he : ∀ i, (e i : ℚ) = D * d i := fun i => by
    have hn : ((d i).den : ℚ) * d i = (d i).num := Rat.den_mul_eq_num _
    rw [show (D : ℚ) = ((d i).den : ℚ) * q i by exact_mod_cast hq i,
      mul_right_comm, hn]
    simp only [e, Int.cast_mul, Int.cast_natCast]
  have hepos : ∀ i, 0 < e i := fun i => by
    exact_mod_cast (he i).symm ▸ mul_pos (Nat.cast_pos.2 hD) (hd i)
  obtain ⟨i₀⟩ := hI
  obtain ⟨d', hd', hg⟩ := Finset.extract_gcd e (s := Finset.univ) ⟨i₀, Finset.mem_univ _⟩
  set g := Finset.univ.gcd e
  have hg0 : 0 < g := lt_of_le_of_ne (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) fun h => by
    have := hd' i₀ (Finset.mem_univ _)
    rw [← h, zero_mul] at this
    exact absurd this (hepos i₀).ne'
  have hpos : ∀ i, 0 < d' i := fun i => by
    have := hepos i
    rw [hd' i (Finset.mem_univ _)] at this
    exact pos_of_mul_pos_right this hg0.le
  have hval : ∀ i, (d' i : ℚ) = D / g * d i := fun i => by
    have hgne : (g : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hgne, ← he i, hd' i (Finset.mem_univ _), Int.cast_mul,
      mul_comm]
  refine ⟨D / g, ⟨frozen, ε, hε, d', hpos, fun _ => hg, fun i j => ?_⟩, by positivity, rfl, rfl,
    hval⟩
  rw [hval, hval, mul_comm (_ / _) (d j), mul_comm (_ / _) (d i), ← div_div, ← div_div,
    hskew i j, neg_div]

end ClusterEnsemble.Sanity
