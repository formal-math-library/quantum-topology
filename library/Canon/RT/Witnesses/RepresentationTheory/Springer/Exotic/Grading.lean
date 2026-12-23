import Canon.RepresentationTheory.Springer.Exotic.Grading
import Mathlib.Algebra.DirectSum.Decomposition

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace RT.Witnesses.RepresentationTheory.Springer.Exotic.Grading

section Idempotents

variable {R : Type*} [Ring R] {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → R) (w : κ → ℤ)

/-- The weight-`n` space for the weights `w` of the summands cut out by the idempotents `e`:
the `r` whose blocks `eᵢ r eⱼ` vanish unless `wᵢ - wⱼ = n`.  For endomorphisms this block goes from
the summand `j` to the summand `i`. -/
def weightSpace (n : ℤ) : AddSubgroup R where
  carrier := {r | ∀ i j, w i - w j ≠ n → e i * r * e j = 0}
  add_mem' := by
    intro a b ha hb i j h
    rw [mul_add, add_mul, ha i j h, hb i j h, add_zero]
  zero_mem' := by
    intro i j _
    rw [mul_zero, zero_mul]
  neg_mem' := by
    intro a ha i j h
    rw [mul_neg, neg_mul, ha i j h, neg_zero]

variable {e} (he : ∀ i j, e i * e j = if i = j then e i else 0)
include he

omit [Fintype κ] in
theorem block_mem (r : R) (i j : κ) : e i * r * e j ∈ weightSpace e w (w i - w j) := by
  intro k l h
  have : e k * (e i * r * e j) * e l = (e k * e i) * r * (e j * e l) := by noncomm_ring
  rw [this, he k i, he j l]
  by_cases hki : k = i
  · by_cases hjl : j = l
    · subst hki hjl; exact absurd rfl h
    · rw [if_neg hjl, mul_zero]
  · rw [if_neg hki, zero_mul, zero_mul]

omit [Fintype κ] in
/-- Each idempotent `eᵢ` has weight `0` (the summand projections are equivariant). -/
theorem idem_mem_zero (i : κ) : e i ∈ weightSpace e w 0 := by
  intro k l h
  rw [he k i]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, he k l]
    by_cases hkl : k = l
    · subst hkl; exact absurd (sub_self _) h
    · rw [if_neg hkl]
  · rw [if_neg hki, zero_mul]

variable (hsum : ∑ i, e i = 1)
include hsum

omit [DecidableEq κ] he in
theorem sum_blocks (r : R) : ∑ i, ∑ j, e i * r * e j = r := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

theorem mul_mem_weightSpace {m n : ℤ} {a b : R} (ha : a ∈ weightSpace e w m)
    (hb : b ∈ weightSpace e w n) : a * b ∈ weightSpace e w (m + n) := by
  intro i j h
  have key : e i * (a * b) * e j = ∑ k, (e i * a * e k) * (e k * b * e j) := by
    have : ∀ k, (e i * a * e k) * (e k * b * e j) = e i * a * e k * b * e j := fun k => by
      rw [show e i * a * e k * (e k * b * e j) = e i * a * (e k * e k) * b * e j by noncomm_ring,
        he k k, if_pos rfl]
    simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    noncomm_ring
  rw [key]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : w i - w k = m
  · have : w k - w j ≠ n := fun h' => h (by omega)
    rw [hb k j this, mul_zero]
  · rw [ha i k hk, zero_mul]

/-- The grading of `R` by the weights `w` of the blocks of the idempotents `e`. -/
noncomputable def gradedRing : GradedRing (weightSpace e w) where
  one_mem := by
    intro i j h
    rw [mul_one, he i j]
    by_cases hij : i = j
    · subst hij; exact absurd (sub_self _) h
    · rw [if_neg hij]
  mul_mem := fun _ _ _ _ ha hb => mul_mem_weightSpace w he hsum ha hb
  decompose' r := ∑ p : κ × κ,
    DirectSum.of (fun n => weightSpace e w n) (w p.1 - w p.2)
      ⟨e p.1 * r * e p.2, block_mem w he r p.1 p.2⟩
  left_inv r := by
    simp only [map_sum, DirectSum.coeAddMonoidHom_of]
    rw [Fintype.sum_prod_type]
    exact sum_blocks hsum r
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero, mul_zero, zero_mul]
      exact Finset.sum_eq_zero fun _ _ => by
        rw [show (⟨0, _⟩ : weightSpace e w _) = 0 from rfl, map_zero]
    | of n y =>
      ext m
      beta_reduce
      rw [DirectSum.coeAddMonoidHom_of, DirectSum.sum_apply, AddSubgroup.val_finsetSum,
        DirectSum.coe_of_apply]
      simp_rw [DirectSum.coe_of_apply]
      by_cases hnm : n = m
      · subst hnm
        rw [if_pos rfl, Fintype.sum_prod_type]
        conv_rhs => rw [← sum_blocks hsum (y : R)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rfl
        · exact (y.2 i j hij).symm
      · rw [if_neg hnm]
        refine Finset.sum_eq_zero fun p _ => ?_
        split_ifs with hp
        · exact y.2 p.1 p.2 (fun h => hnm (h.symm.trans hp))
        · rfl
    | add x y hx hy =>
      beta_reduce at hx hy ⊢
      conv_rhs => rw [← hx, ← hy]
      rw [← Finset.sum_add_distrib, map_add]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← map_add (DirectSum.of (fun n => weightSpace e w n) (w p.1 - w p.2))]
      congr 1
      apply Subtype.ext
      show e p.1 * ((_ : R) + _) * e p.2 = e p.1 * _ * e p.2 + e p.1 * _ * e p.2
      rw [mul_add, add_mul]

end Idempotents

section Scheme

/-- The base `Spec ℤ`. -/
noncomputable abbrev specZ : AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Spec (CommRingCat.of (ULift.{u} ℤ))

/-- The family `(𝒪, 𝒪)` of two copies of the structure sheaf of `Spec ℤ`. -/
noncomputable abbrev twoCopies : ULift.{u} Bool → (specZ.{u}).Modules :=
  fun _ => .unit (specZ.{u}).ringCatSheaf

/-- The `Gm`-weights: `𝒪` in weight `0`, `𝒪⟨1⟩` in weight `1`. -/
def bigWeight : ULift.{u} Bool → ℤ := fun b => if b.down then 1 else 0

/-- The idempotent of `End(𝒪 ⊕ 𝒪)` projecting onto the summand `b`. -/
noncomputable def summandIdem (b : ULift.{u} Bool) : End (∐ twoCopies.{u}) :=
  Sigma.desc fun c => if c = b then Sigma.ι twoCopies c else 0

theorem ι_summandIdem (a b : ULift.{u} Bool) :
    Sigma.ι twoCopies a ≫ summandIdem b = if a = b then Sigma.ι twoCopies a else 0 := by
  simp only [summandIdem, Sigma.ι_desc]

theorem summandIdem_mul (i j : ULift.{u} Bool) :
    summandIdem i * summandIdem j = if i = j then summandIdem i else 0 := by
  change summandIdem j ≫ summandIdem i = _
  refine Sigma.hom_ext _ _ fun a => ?_
  rw [← Category.assoc, ι_summandIdem]
  split_ifs with haj hij hij <;> simp_all [ι_summandIdem, eq_comm]

theorem sum_summandIdem : ∑ b, summandIdem.{u} b = 1 := by
  change _ = 𝟙 _
  refine Sigma.hom_ext _ _ fun a => ?_
  rw [Preadditive.comp_sum, Category.comp_id]
  simp_rw [ι_summandIdem]
  rw [Finset.sum_ite_eq Finset.univ a, if_pos (Finset.mem_univ _)]

/-- The grading of the ring `End(𝒪 ⊕ 𝒪⟨1⟩)` on `Spec ℤ` by the weights `0` and `1` of the two
summands: the diagonal blocks have weight `0`, `Hom(𝒪, 𝒪⟨1⟩)` weight `1` and `Hom(𝒪⟨1⟩, 𝒪)`
weight `-1`.  The weight spaces are given here by the blocks, not by a `SheafEquivariance`. -/
noncomputable abbrev gradedEndTwoCopies :
    GradedRing (weightSpace summandIdem.{u} bigWeight.{u}) :=
  gradedRing bigWeight summandIdem_mul sum_summandIdem

/-- The identity of `𝒪` as a morphism from the summand `a` to the summand `b`. -/
noncomputable def unitMap (a b : ULift.{u} Bool) : End (∐ twoCopies.{u}) :=
  Sigma.desc fun c => if c = a then Sigma.ι twoCopies b else 0

/-- It has the weight of its target less that of its source. -/
theorem unitMap_mem (a b : ULift.{u} Bool) :
    unitMap a b ∈ weightSpace summandIdem.{u} bigWeight.{u} (bigWeight b - bigWeight a) := by
  intro i j h
  change summandIdem j ≫ unitMap a b ≫ summandIdem i = 0
  refine Sigma.hom_ext _ _ fun c => ?_
  rw [← Category.assoc, ι_summandIdem, comp_zero]
  split_ifs with hc
  · subst hc
    rw [← Category.assoc, unitMap, Sigma.ι_desc]
    split_ifs with h1
    · subst h1
      rw [ι_summandIdem, if_neg]
      rintro rfl
      exact h rfl
    · rw [zero_comp]
  · rw [zero_comp]

theorem id_unit_ne_zero : 𝟙 (twoCopies.{u} ⟨true⟩) ≠ 0 := by
  intro h
  have h1 : (1 : Γ(specZ.{u}, ⊤)) = 0 := congrArg
    (fun f : twoCopies.{u} ⟨true⟩ ⟶ twoCopies ⟨true⟩ =>
      f.val.app (Opposite.op ⊤) (1 : Γ(specZ.{u}, ⊤))) h
  have x : specZ.{u} := Classical.arbitrary (PrimeSpectrum (ULift.{u} ℤ))
  have : Nonempty (⊤ : specZ.{u}.Opens) := ⟨⟨x, trivial⟩⟩
  exact one_ne_zero h1

/-- The morphism `𝒪 → 𝒪⟨1⟩` has weight `1` and no other. -/
theorem unitMap_mem_iff (n : ℤ) :
    unitMap.{u} ⟨false⟩ ⟨true⟩ ∈ weightSpace summandIdem.{u} bigWeight.{u} n ↔ n = 1 := by
  refine ⟨fun h => by_contra fun hn => id_unit_ne_zero.{u} ?_, ?_⟩
  swap
  · rintro rfl
    exact unitMap_mem ⟨false⟩ ⟨true⟩
  have h0 : summandIdem ⟨false⟩ ≫ unitMap ⟨false⟩ ⟨true⟩ ≫ summandIdem.{u} ⟨true⟩ = 0 :=
    h ⟨true⟩ ⟨false⟩ (Ne.symm hn)
  have h1 : Sigma.ι twoCopies.{u} ⟨true⟩ = 0 := by
    have := congrArg (Sigma.ι twoCopies.{u} ⟨false⟩ ≫ ·) h0
    simpa [unitMap, ← Category.assoc, ι_summandIdem] using this
  have := congrArg (· ≫ Sigma.desc fun _ => 𝟙 (twoCopies.{u} ⟨true⟩)) h1
  exact (Sigma.ι_desc _ _).symm.trans (this.trans zero_comp)

end Scheme

end RT.Witnesses.RepresentationTheory.Springer.Exotic.Grading
