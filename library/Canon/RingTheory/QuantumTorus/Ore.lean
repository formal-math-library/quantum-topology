import Canon.Skein.QuantumTorus.Based
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.OreLocalization.OreSet

noncomputable section

open OreLocalization
open scoped Pointwise nonZeroDivisors

namespace LinearMap.BilinForm.QuantumTorus

universe u v

/-- The left Ore condition for a quantum torus without zero divisors: if `T` has no zero
divisors, its nonzero elements form a left Ore set in Mathlib's sense. -/
def OreOfNoZeroDivisors (R : Type u) [CommRing R] (L : Type v) [AddCommGroup L] (ω : Rˣ)
    (β : LinearMap.BilinForm ℤ L) : Prop :=
  NoZeroDivisors (QuantumTorus R ω β) → Nonempty (OreSet (QuantumTorus R ω β)⁰)

/-- A quantum torus over a domain on a free abelian group of finite rank has no zero divisors. -/
def NoZeroDivisorsOfFree (R : Type u) [CommRing R] (L : Type v) [AddCommGroup L] (ω : Rˣ)
    (β : LinearMap.BilinForm ℤ L) : Prop :=
  IsDomain R → Module.Free ℤ L → Module.Finite ℤ L → NoZeroDivisors (QuantumTorus R ω β)

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] (ω : Rˣ)
  (β : LinearMap.BilinForm ℤ L)

/-- The multiplication law of the monomials: `X^a X^b = ω^{β(a,b)} X^{a+b}`. -/
theorem monomial_mul_monomial_eq (a b : L) :
    monomial R ω β a * monomial R ω β b =
      algebraMap R _ ↑(ω ^ β a b) * monomial R ω β (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The `R`-span of the monomials `X^u`, `u ∈ P`. -/
def monomialSpan (P : Set L) : Submodule R (QuantumTorus R ω β) :=
  Submodule.span R (monomial R ω β '' P)

/-- Products of the spans over `P` and `S` lie in the span over `P + S`. -/
theorem mul_mem_monomialSpan {P S : Set L} {x y : QuantumTorus R ω β}
    (hx : x ∈ monomialSpan ω β P) (hy : y ∈ monomialSpan ω β S) :
    x * y ∈ monomialSpan ω β (P + S) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [monomialSpan, monomialSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  change _ * _ ∈ _
  rw [monomial_mul_monomial_eq, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, Set.add_mem_add ha hb, rfl⟩)

/-- Every element lies in the span of the monomials over its support in the basis. -/
theorem mem_monomialSpan_support (x : QuantumTorus R ω β) :
    x ∈ monomialSpan ω β ↑((basis ω β).repr x).support := by
  have h := (basis ω β).mem_span_repr_support x
  rwa [basis, Module.Basis.coe_mk] at h

/-- The doubling step: if the right translates `V_P a` and `V_P s` meet only in `0`, then
`2 #P ≤ #Q` for any `Q` containing `P + supp a` and `P + supp s`. -/
theorem two_mul_card_le [Nontrivial R] [NoZeroDivisors (QuantumTorus R ω β)]
    (a s : QuantumTorus R ω β) (ha : a ≠ 0) (hs : s ≠ 0) (P Q : Finset L)
    (hQa : (P : Set L) + ↑((basis ω β).repr a).support ⊆ Q)
    (hQs : (P : Set L) + ↑((basis ω β).repr s).support ⊆ Q)
    (hdis : Disjoint ((monomialSpan ω β (P : Set L)).map (LinearMap.mulRight R a))
      ((monomialSpan ω β (P : Set L)).map (LinearMap.mulRight R s))) :
    2 * P.card ≤ Q.card := by
  classical
  have hmono : LinearIndependent R (fun u : P => monomial R ω β (u : L)) := by
    have h := (basis ω β).linearIndependent.comp (Subtype.val : P → L) Subtype.val_injective
    rwa [basis, Module.Basis.coe_mk] at h
  have hker : ∀ c : QuantumTorus R ω β, c ≠ 0 → LinearMap.ker (LinearMap.mulRight R c) = ⊥ :=
    fun c hc => LinearMap.ker_eq_bot.2 fun x y h => mul_right_cancel₀ hc h
  have hspan : ∀ c : QuantumTorus R ω β,
      Submodule.span R (Set.range fun u : P => monomial R ω β (u : L) * c) =
        (monomialSpan ω β (P : Set L)).map (LinearMap.mulRight R c) := fun c => by
    rw [monomialSpan, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, LinearMap.mulRight_apply, Subtype.exists,
      Finset.mem_coe, exists_prop]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have e : ∀ c : QuantumTorus R ω β, (⇑(LinearMap.mulRight R c) ∘
      fun u : P => monomial R ω β (u : L)) = fun u : P => monomial R ω β (u : L) * c :=
    fun c => rfl
  have hind := (hmono.map' _ (hker a ha)).sum_type (hmono.map' _ (hker s hs))
    (by rw [e, e, hspan, hspan]; exact hdis)
  rw [e, e] at hind
  let w : Finset (QuantumTorus R ω β) := Q.image (monomial R ω β)
  have hin : ∀ c : QuantumTorus R ω β,
      (P : Set L) + ↑((basis ω β).repr c).support ⊆ Q →
      ∀ u : P, monomial R ω β (u : L) * c ∈ Submodule.span R (w : Set _) := by
    intro c hc u
    have h := mul_mem_monomialSpan ω β (P := (P : Set L))
      (Submodule.subset_span ⟨u, u.2, rfl⟩) (mem_monomialSpan_support ω β c)
    refine Submodule.span_mono ?_ h
    rintro _ ⟨x, hx, rfl⟩
    simp only [w, Finset.coe_image]
    exact ⟨x, hc hx, rfl⟩
  have hle : Set.range (Sum.elim (fun u : P => monomial R ω β (u : L) * a)
      (fun u : P => monomial R ω β (u : L) * s)) ⊆
      (Submodule.span R (w : Set (QuantumTorus R ω β)) : Set (QuantumTorus R ω β)) := by
    rintro _ ⟨u | u, rfl⟩
    · exact hin a hQa u
    · exact hin s hQs u
  have hcard := linearIndependent_le_span_aux' (R := R) (M := QuantumTorus R ω β) (ι := P ⊕ P)
    (Sum.elim (fun u : P => monomial R ω β (u : L) * a)
      (fun u : P => monomial R ω β (u : L) * s)) hind
    (w : Set (QuantumTorus R ω β)) hle
  simp only [Fintype.card_sum, Fintype.card_coe, Finset.coe_sort_coe] at hcard
  have hw : w.card ≤ Q.card := Finset.card_image_le
  omega

section Box

variable [DecidableEq L]

/-- The box `B N = {∑ n_g g | 0 ≤ n_g ≤ N}` spanned by a finite set `G ⊆ L`. -/
def growthBox (G : Finset L) (N : ℕ) : Finset L :=
  (Fintype.piFinset fun _ : G => Finset.range (N + 1)).image fun n => ∑ g : G, n g • (g : L)

/-- The box `B N` has at most `(N+1)^#G` points. -/
theorem card_growthBox_le (G : Finset L) (N : ℕ) : (growthBox G N).card ≤ (N + 1) ^ G.card := by
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
    Fintype.card_coe]

/-- `0` lies in every box. -/
theorem zero_mem_growthBox (G : Finset L) (N : ℕ) : (0 : L) ∈ growthBox G N :=
  Finset.mem_image.2 ⟨0, Fintype.mem_piFinset.2 fun _ => Finset.mem_range.2 (Nat.succ_pos N),
    by simp⟩

/-- `B N + G ⊆ B (N+1)`. -/
theorem add_subset_growthBox (G : Finset L) (N : ℕ) :
    (growthBox G N : Set L) + (G : Set L) ⊆ (growthBox G (N + 1) : Set L) := by
  rintro _ ⟨u, hu, h, hh, rfl⟩
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
  let g₀ : G := ⟨h, hh⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨n + Pi.single g₀ 1,
    Fintype.mem_piFinset.2 fun g => ?_, ?_⟩)
  · have h1 := Finset.mem_range.1 (Fintype.mem_piFinset.1 hn g)
    have h2 : (Pi.single g₀ 1 : G → ℕ) g ≤ 1 := by
      by_cases hg : g = g₀
      · subst hg; simp
      · simp [hg]
    rw [Finset.mem_range, Pi.add_apply]
    omega
  · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single g₀ fun g hg => by simp [hg]]
    simp [g₀]

end Box

/-- Polynomial growth loses to doubling: some `N` has `(N+1)^k < 2^N`. -/
theorem exists_pow_lt_two_pow (k : ℕ) : ∃ N : ℕ, (N + 1) ^ k < 2 ^ N := by
  have hj : (4 * k + 4) * k + 1 < 2 ^ (4 * k + 4) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 4 * (k + 1) + 4 = (4 * k + 4) + 4 by ring, pow_add]
      nlinarith
  refine ⟨2 ^ (4 * k + 4) - 1, ?_⟩
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul]
  exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- For nonzero `a`, `s` of a quantum torus without zero divisors, some nonzero `x` and some `y`
have `x a = y s`. -/
theorem exists_ne_zero_mul_eq_mul [Nontrivial R] [NoZeroDivisors (QuantumTorus R ω β)]
    {a s : QuantumTorus R ω β} (ha : a ≠ 0) (hs : s ≠ 0) :
    ∃ x y : QuantumTorus R ω β, x ≠ 0 ∧ x * a = y * s := by
  classical
  let G : Finset L := insert 0 (((basis ω β).repr a).support ∪ ((basis ω β).repr s).support)
  by_contra hno
  push Not at hno
  have hdis : ∀ N,
      Disjoint ((monomialSpan ω β (growthBox G N : Set L)).map (LinearMap.mulRight R a))
        ((monomialSpan ω β (growthBox G N : Set L)).map (LinearMap.mulRight R s)) := by
    intro N
    rw [Submodule.disjoint_def]
    rintro z ⟨x, -, rfl⟩ ⟨y, -, hy⟩
    by_contra hz
    have hx : x ≠ 0 := by rintro rfl; exact hz (map_zero _)
    exact hno x y hx (by simpa only [LinearMap.mulRight_apply] using hy.symm)
  have hsub : ∀ (c : QuantumTorus R ω β) (N : ℕ), ((basis ω β).repr c).support ⊆ G →
      (growthBox G N : Set L) + ↑((basis ω β).repr c).support ⊆ ↑(growthBox G (N + 1)) :=
    fun c N hc =>
      (Set.add_subset_add_left (Finset.coe_subset.2 hc)).trans (add_subset_growthBox G N)
  have hgrow : ∀ N, 2 ^ N ≤ (growthBox G N).card := by
    intro N
    induction N with
    | zero => rw [pow_zero]; exact Finset.card_pos.2 ⟨0, zero_mem_growthBox G 0⟩
    | succ N ih =>
      have h2 := two_mul_card_le ω β a s ha hs (growthBox G N) (growthBox G (N + 1))
        (hsub a N fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
        (hsub s N fun x hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)) (hdis N)
      rw [pow_succ]
      omega
  obtain ⟨N, hN⟩ := exists_pow_lt_two_pow G.card
  exact absurd ((hgrow N).trans (card_growthBox_le G N)) (not_le.2 hN)

/-- A quantum torus without zero divisors is a left Ore domain: its nonzero elements form a left
Ore set. -/
theorem nonempty_oreSet [NoZeroDivisors (QuantumTorus R ω β)] :
    Nonempty (OreSet (QuantumTorus R ω β)⁰) := by
  refine nonempty_oreSet_iff_of_noZeroDivisors.2 fun r s => ?_
  rcases subsingleton_or_nontrivial (QuantumTorus R ω β) with hT | hT
  · exact ⟨0, 1, Subsingleton.elim _ _⟩
  have : Nontrivial R := (algebraMap R (QuantumTorus R ω β)).domain_nontrivial
  by_cases hr : r = 0
  · exact ⟨0, 1, by rw [hr, mul_zero, zero_mul]⟩
  obtain ⟨x, y, hx, h⟩ := exists_ne_zero_mul_eq_mul ω β hr (nonZeroDivisors.ne_zero s.2)
  exact ⟨y, ⟨x, mem_nonZeroDivisors_of_ne_zero hx⟩, h⟩

/-- The left Ore condition for every quantum torus without zero divisors. -/
theorem oreOfNoZeroDivisors (R : Type u) [CommRing R] (L : Type v) [AddCommGroup L] (ω : Rˣ)
    (β : LinearMap.BilinForm ℤ L) : OreOfNoZeroDivisors R L ω β :=
  fun _ => nonempty_oreSet ω β

end LinearMap.BilinForm.QuantumTorus
