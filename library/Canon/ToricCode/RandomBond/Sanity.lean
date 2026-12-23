import Canon.CombinatorialMap.Homology.Sanity
import Canon.Lemmas.FurtherNotions.RandomBond.FurtherErrors
import Canon.Lemmas.FurtherNotions.ToricCode.DisorderedRows
import Canon.Lemmas.FurtherNotions.ToricCode.Magnetisation
import Canon.Lemmas.ToricCode.NontrivialCycles
import Canon.ToricCode.RandomBond
import Canon.ToricCode.NoisyMemory.Sanity
import Canon.ToricCode.RandomBond.SanityCycles
import Mathlib.Analysis.SpecificLimits.Normed
import Canon.Lemmas.FerromagneticPoint.CriticalPoints
import Canon.Lemmas.FerromagneticPoint.MagnetisationLimit
import Canon.Lemmas.FerromagneticPoint.SpinCorrelations
import Canon.Lemmas.FurtherNotions.ToricCode.MeanWallCost

/-!
# Tests for perfect syndromes and the random-bond Ising model

Edges of the lattice and bonds between neighbouring faces correspond, the partition function on
the Nishimori line is twice the probability of a class up to a constant, and the domain-wall free
energy is the least free-energy cost of a nontrivial cycle. Decoders exist, the trivial pair of
functions is none, and at `p = 1/2` every decoder fails with probability `15/16`. A Peierls
count of closed trails shows that for `p ≤ 1/256` the model is ordered and decoding succeeds in the
limit; erasing each edge with probability `1/2` and the duality of cycles and cocycles show
that for `1/4 ≤ p ≤ 1/2` neither holds. The magnetisation agrees with this in both ranges, and
wherever the model is ordered two rows of fixed spins are parallel, while for `3/14 ≤ p ≤ 1/2`
opposite rows are uncorrelated. Both critical probabilities are therefore between `1/256` and `1/4`,
and they are equal; they are also the point up to which the cost of a domain wall, averaged over the
bonds, diverges, and the critical point of the magnetisation.
-/

namespace ToricCode

namespace RandomBondSanity

open CombinatorialMapB Filter NoisyMemorySanity FurtherNotions.RandomBond Topology
open scoped Classical

variable {L : ℕ} [NeZero L]

/-! ### The straight cycles -/

/-- Value: the straight cycles have no boundary, do not bound, and are not homologous. -/
theorem straightCycles :
    (squareTorus L).boundary (horizontalCycle L) = 0 ∧
      (squareTorus L).boundary (verticalCycle L) = 0 ∧
        horizontalCycle L ∉ (squareTorus L).boundaries ∧
          verticalCycle L ∉ (squareTorus L).boundaries ∧
            horizontalCycle L + verticalCycle L ∉ (squareTorus L).boundaries := by
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := horizontal_verticalCycle (L := L)
  refine ⟨a₁, b₁, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    obtain ⟨-, h₁, h₂⟩ := (mem_boundaries_iff _).1 h
  · exact one_ne_zero (a₂.symm.trans h₁)
  · exact one_ne_zero (b₃.symm.trans h₂)
  · rw [(wind_add _ _).1, a₂, b₂, add_zero] at h₁
    exact one_ne_zero h₁

/-! ### Bonds -/

/-- Link: the two faces of an edge are those at which its coboundary lies. -/
theorem dual_boundary_single_edgeFaces (e : ZMod L × ZMod L × Fin 2) :
    (squareTorus L).dual.boundary (Pi.single e 1) =
      Pi.single (edgeFaces L e).1 1 + Pi.single (edgeFaces L e).2 1 := by
  funext f
  rw [dual_boundary_apply, dotProduct_single, mul_one]
  obtain ⟨x, y, d⟩ := e
  revert d
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [faceVec_apply_zero]
    simp [edgeFaces, Pi.single_apply, eq_comm]
  · rw [faceVec_apply_one]
    simp [edgeFaces, Pi.single_apply, eq_comm]

/-- The boundary of a chain of faces. -/
noncomputable def facesBoundary (c : ZMod L × ZMod L → ZMod 2) : EdgeChain L :=
  fun e => c (edgeFaces L e).1 + c (edgeFaces L e).2

/-- A chain bounds exactly when it is the boundary of a chain of faces. -/
theorem mem_boundaries_iff_exists (z : EdgeChain L) :
    z ∈ (squareTorus L).boundaries ↔ ∃ c, facesBoundary c = z := by
  rw [boundaries_squareTorus, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => Eq.congr_left (funext fun e => ?_)
  obtain ⟨x, y, d⟩ := e
  revert d
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceVec_apply_zero, mul_add,
      mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, faceVec_apply_one, mul_add,
      mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rfl

/-- The sign of a number modulo two. -/
def sign (a : ZMod 2) : ℤˣ :=
  if a = 0 then 1 else -1

/-- Signs turn sums into products. -/
theorem sign_add : ∀ a b : ZMod 2, sign (a + b) = sign a * sign b := by
  decide

omit [NeZero L] in
/-- The signs of a sum of chains are the products of the signs. -/
theorem bondSigns_add (c d : EdgeChain L) :
    bondSigns L (c + d) = bondSigns L c * bondSigns L d :=
  funext fun e => sign_add (c e) (d e)

omit [NeZero L] in
/-- Property: every choice of bond signs is that of a chain. -/
theorem exists_bondSigns_eq (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) : ∃ c, bondSigns L c = τ :=
  ⟨fun e => if τ e = 1 then 0 else 1, funext fun e => by
    rcases Int.units_eq_one_or (τ e) with h | h <;> simp [bondSigns, h]⟩

omit [NeZero L] in
/-- Value: the signs of the empty chain are all positive, those of the full chain all
negative. -/
theorem bondSigns_zero_one :
    bondSigns L (0 : EdgeChain L) = 1 ∧ bondSigns L (1 : EdgeChain L) = -1 :=
  ⟨funext fun _ => if_pos rfl, funext fun _ => if_neg one_ne_zero⟩

/-- Property: reversing the bonds along the boundary of a set of faces does not change the
partition function. -/
theorem randomBondPartition_mul (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) {z : EdgeChain L}
    (hz : z ∈ (squareTorus L).boundaries) :
    randomBondPartition L β (τ * bondSigns L z) = randomBondPartition L β τ := by
  obtain ⟨c, rfl⟩ := (mem_boundaries_iff_exists z).1 hz
  unfold randomBondPartition
  refine Fintype.sum_equiv (Equiv.mulRight fun f => sign (c f)) _ _ fun σ => ?_
  congr 2
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  simp only [Equiv.coe_mulRight, Pi.mul_apply]
  rw [show bondSigns L (facesBoundary c) e = sign (c (edgeFaces L e).1 + c (edgeFaces L e).2)
    from rfl, sign_add]
  ac_rfl

/-- Cycles of the same class reverse bonds to the same effect. -/
theorem randomBondPartition_mul_congr (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ)
    {z w : EdgeChain L} (h : z + w ∈ (squareTorus L).boundaries) :
    randomBondPartition L β (τ * bondSigns L z) = randomBondPartition L β (τ * bondSigns L w) := by
  rw [← randomBondPartition_mul β (τ * bondSigns L w) h, mul_assoc, ← bondSigns_add]
  congr 3
  funext e
  simp only [Pi.add_apply]
  grind

/-- Property: the partition function is positive. -/
theorem randomBondPartition_pos (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    0 < randomBondPartition L β τ :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Value: at `β = 0` every configuration counts once, `2 ^ (L²)` in all. -/
theorem randomBondPartition_zero (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    randomBondPartition L 0 τ = 2 ^ (L ^ 2) := by
  simp [randomBondPartition, sq]

/-- Value: on the torus with one face, whose two bonds join the face to itself, the partition
function is `2 exp (β (τ₀ + τ₁))`. -/
theorem randomBondPartition_one (β : ℝ) (τ : ZMod 1 × ZMod 1 × Fin 2 → ℤˣ) :
    randomBondPartition 1 β τ =
      2 * Real.exp (β * (((τ (0, 0, 0) : ℤ) : ℝ) + ((τ (0, 0, 1) : ℤ) : ℝ))) := by
  have h : ∀ σ : ZMod 1 × ZMod 1 → ℤˣ, ∀ e : ZMod 1 × ZMod 1 × Fin 2,
      τ e * σ (edgeFaces 1 e).1 * σ (edgeFaces 1 e).2 = τ e := fun σ e => by
    rw [Subsingleton.elim (edgeFaces 1 e).2 (edgeFaces 1 e).1, mul_assoc, Int.units_mul_self,
      mul_one]
  simp only [randomBondPartition, h]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_units_int, Fintype.card_prod, ZMod.card, one_mul, pow_one,
    Fintype.sum_subsingleton _ (0 : ZMod 1), nsmul_eq_mul, Nat.cast_ofNat]

/-! ### The Nishimori line and the probability of a class -/

/-- Property: on the Nishimori line `exp (-2 β) = p / (1 - p)`. -/
theorem exp_nishimoriCoupling {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    Real.exp (-2 * nishimoriCoupling p) = p / (1 - p) := by
  rw [nishimoriCoupling, show -2 * (Real.log ((1 - p) / p) / 2) = -Real.log ((1 - p) / p) by ring,
    Real.exp_neg, Real.exp_log (div_pos (by linarith) h₀), inv_div]

/-- Value: the coupling vanishes at `p = 1/2` and is positive below. -/
theorem nishimoriCoupling_half :
    nishimoriCoupling (1 / 2) = 0 ∧ ∀ p, 0 < p → p < 1 / 2 → 0 < nishimoriCoupling p := by
  refine ⟨by norm_num [nishimoriCoupling], fun p h₀ h₁ => ?_⟩
  have : 1 < (1 - p) / p := (one_lt_div h₀).2 (by linarith)
  exact div_pos (Real.log_pos this) two_pos

/-- Value: the coupling is `1` at `p = 1 / (1 + e²)`. -/
theorem nishimoriCoupling_eq_one : nishimoriCoupling (1 / (1 + Real.exp 2)) = 1 := by
  have h := Real.exp_pos 2
  rw [nishimoriCoupling, show (1 - 1 / (1 + Real.exp 2)) / (1 / (1 + Real.exp 2)) = Real.exp 2 by
    field_simp
    ring, Real.log_exp]
  norm_num

/-- A function that is fixed by both unit translations is constant. -/
theorem eq_of_facesBoundary_eq_zero {c : ZMod L × ZMod L → ZMod 2} (h : facesBoundary c = 0)
    (f : ZMod L × ZMod L) : c f = c 0 := by
  obtain ⟨x, y⟩ := f
  have h0 : ∀ a b, c (a, b) = c (a, b - 1) := fun a b =>
    CharTwo.add_eq_zero.1 (congrFun h (a, b, 0))
  have h1 : ∀ a b, c (a, b) = c (a - 1, b) := fun a b =>
    CharTwo.add_eq_zero.1 (congrFun h (a, b, 1))
  rw [eq_of_shift_invariant (fun b => c (x, b)) (fun b => by
    rw [h0 x (b + 1), add_sub_cancel_right]) y]
  exact eq_of_shift_invariant (fun a => c (a, 0)) (fun a => by
    rw [h1 (a + 1) 0, add_sub_cancel_right]) x

/-- Summing over chains of faces counts each boundary twice. -/
theorem sum_facesBoundary (g : EdgeChain L → ℝ) :
    ∑ c, g (facesBoundary c) =
      2 * ∑ z : EdgeChain L with z ∈ (squareTorus L).boundaries, g z := by
  rw [← Finset.sum_fiberwise Finset.univ facesBoundary fun c => g (facesBoundary c),
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_congr rfl fun c hc => congrArg g (Finset.mem_filter.1 hc).2, Finset.sum_const,
    nsmul_eq_mul]
  split_ifs with hz
  · obtain ⟨c₀, rfl⟩ := (mem_boundaries_iff_exists z).1 hz
    have hset : (Finset.univ.filter fun c => facesBoundary c = facesBoundary c₀) =
        {c₀, c₀ + 1} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have h' : facesBoundary (c + c₀) = 0 := funext fun e => by
          have := congrFun h e
          simp only [facesBoundary, Pi.add_apply, Pi.zero_apply] at this ⊢
          grind
        have hk := eq_of_facesBoundary_eq_zero h'
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) ((c + c₀) 0) with h0 | h0
        · exact Or.inl (funext fun f => CharTwo.add_eq_zero.1 ((hk f).trans h0))
        · exact Or.inr (funext fun f => by
            have := (hk f).trans h0
            simp only [Pi.add_apply, Pi.one_apply] at this ⊢
            grind)
      · rintro (rfl | rfl)
        · rfl
        · funext e
          simp only [facesBoundary, Pi.add_apply, Pi.one_apply]
          grind
    rw [hset, Finset.card_pair fun h => by simpa using congrFun h 0]
    norm_num
  · rw [Finset.filter_eq_empty_iff.2 fun c _ h => hz ((mem_boundaries_iff_exists z).2 ⟨c, h⟩)]
    simp

/-- Link: twice the probability of the class of `c` is the partition function with the bonds of
`c` reversed, times `(p (1 - p)) ^ (L²)`. -/
theorem two_mul_classWeight {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (c : EdgeChain L) :
    2 * classWeight L p (squareTorus L).boundaries c =
      (p * (1 - p)) ^ L ^ 2 * randomBondPartition L (nishimoriCoupling p) (bondSigns L c) := by
  set β := nishimoriCoupling p with hβ
  have hq : 0 < 1 - p := by linarith
  have hflip : Real.exp β * (p / (1 - p)) = Real.exp (-β) := by
    rw [← exp_nishimoriCoupling h₀ h₁, ← hβ, ← Real.exp_add]
    ring_nf
  have hterm : ∀ b : ZMod 2, Real.exp (β * (((sign b : ℤˣ) : ℤ) : ℝ)) =
      Real.exp β * if b = 0 then 1 else p / (1 - p) := by
    intro b
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl <;>
      simp [sign, hflip]
  have hN : Fintype.card (ZMod L × ZMod L × Fin 2) = 2 * L ^ 2 := by
    simp [ZMod.card, sq]
    ring
  have hweight : ∀ b : EdgeChain L, bernoulliWeight p b =
      (p * (1 - p)) ^ L ^ 2 *
        Real.exp (β * ∑ e, (((sign (b e) : ℤˣ) : ℤ) : ℝ)) := by
    intro b
    have hK : (p * (1 - p)) * (Real.exp β * Real.exp β) = (1 - p) ^ 2 := by
      have h2 : Real.exp (-2 * β) * (Real.exp β * Real.exp β) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
        simp
      rw [exp_nishimoriCoupling h₀ h₁] at h2
      field_simp at h2
      nlinarith [h2]
    rw [Finset.mul_sum, Real.exp_sum]
    simp only [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hN, ← mul_assoc,
      pow_mul (Real.exp β), ← mul_pow, sq (Real.exp β), hK, ← pow_mul, ← hN, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    split_ifs
    · rw [mul_one]
    · field_simp
  have hshift : classWeight L p (squareTorus L).boundaries c =
      ∑ z : EdgeChain L with z ∈ (squareTorus L).boundaries, bernoulliWeight p (c + z) := by
    rw [classWeight, Finset.sum_filter, Finset.sum_filter,
      ← Equiv.sum_comp (Equiv.addLeft c) (fun e => if e + c ∈ (squareTorus L).boundaries then
        bernoulliWeight p e else 0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Equiv.coe_addLeft, show c + z + c = z by rw [add_comm, ← add_assoc,
      ZModModule.add_self, zero_add]]
  rw [hshift, ← sum_facesBoundary, randomBondPartition, Finset.mul_sum]
  let φ : (ZMod L × ZMod L → ZMod 2) ≃ (ZMod L × ZMod L → ℤˣ) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.ofBijective sign (by decide))
  refine Fintype.sum_equiv φ _ _ fun s => ?_
  rw [hweight]
  congr 3
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 2
  show sign (c e + (s (edgeFaces L e).1 + s (edgeFaces L e).2)) =
    sign (c e) * sign (s (edgeFaces L e).1) * sign (s (edgeFaces L e).2)
  rw [sign_add, sign_add, mul_assoc]

/-! ### The domain-wall free energy -/

/-- A difference of free energies is the logarithm of a ratio of class probabilities. -/
theorem log_randomBondPartition_sub {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (c z : EdgeChain L) :
    Real.log (randomBondPartition L (nishimoriCoupling p) (bondSigns L c)) -
        Real.log (randomBondPartition L (nishimoriCoupling p) (bondSigns L c * bondSigns L z)) =
      Real.log (classWeight L p (squareTorus L).boundaries c) -
        Real.log (classWeight L p (squareTorus L).boundaries (c + z)) := by
  have hne : ((p * (1 - p)) ^ L ^ 2 : ℝ) ≠ 0 := (pow_pos (mul_pos h₀ (by linarith)) _).ne'
  have h : ∀ d, Real.log 2 + Real.log (classWeight L p (squareTorus L).boundaries d) =
      Real.log ((p * (1 - p)) ^ L ^ 2) +
        Real.log (randomBondPartition L (nishimoriCoupling p) (bondSigns L d)) := fun d => by
    rw [← Real.log_mul two_ne_zero (classWeight_pos h₀ h₁ _ d).ne', two_mul_classWeight h₀ h₁,
      Real.log_mul hne (randomBondPartition_pos _ _).ne']
  rw [← bondSigns_add]
  linarith [h c, h (c + z)]

/-- Property: cycles of one homology class cost the same, and a wall around a bounded region
costs nothing. -/
theorem domainWallFreeEnergy_congr (p : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    (∀ z w : EdgeChain L, z + w ∈ (squareTorus L).boundaries →
        domainWallFreeEnergy L p τ z = domainWallFreeEnergy L p τ w) ∧
      ∀ z ∈ (squareTorus L).boundaries, domainWallFreeEnergy L p τ z = 0 := by
  have hcongr : ∀ z w : EdgeChain L, z + w ∈ (squareTorus L).boundaries →
      domainWallFreeEnergy L p τ z = domainWallFreeEnergy L p τ w := fun z w h => by
    rw [domainWallFreeEnergy, domainWallFreeEnergy, randomBondPartition_mul_congr _ τ h]
  refine ⟨hcongr, fun z hz => ?_⟩
  rw [hcongr z 0 (by rwa [add_zero]), domainWallFreeEnergy, (bondSigns_zero_one (L := L)).1,
    mul_one, sub_self]

/-- Property: the cost of the cheapest of the three straight walls is the least cost in free
energy of reversing the bonds along a cycle that does not bound. -/
theorem isLeast_cheapestDomainWall (p : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    IsLeast {r | ∃ z : EdgeChain L, (squareTorus L).boundary z = 0 ∧
        z ∉ (squareTorus L).boundaries ∧
        Real.log (randomBondPartition L (nishimoriCoupling p) τ) -
          Real.log (randomBondPartition L (nishimoriCoupling p) (τ * bondSigns L z)) = r}
      (cheapestDomainWall L p τ) := by
  have hmem : ∀ k : ZMod 2 × ZMod 2, k ≠ 0 → ∀ z, straightCycle k = z →
      Real.log (randomBondPartition L (nishimoriCoupling p) τ) -
          Real.log (randomBondPartition L (nishimoriCoupling p) (τ * bondSigns L z)) ∈
        {r | ∃ z : EdgeChain L, (squareTorus L).boundary z = 0 ∧
          z ∉ (squareTorus L).boundaries ∧
          Real.log (randomBondPartition L (nishimoriCoupling p) τ) -
            Real.log (randomBondPartition L (nishimoriCoupling p) (τ * bondSigns L z)) = r} := by
    rintro k hk z rfl
    exact ⟨_, (straightCycle_spec k).1, straightCycle_notMem hk, rfl⟩
  have hh : straightCycle (L := L) (1, 0) = horizontalCycle L := by simp [straightCycle]
  have hv : straightCycle (L := L) (0, 1) = verticalCycle L := by simp [straightCycle]
  have hhv : straightCycle (L := L) (1, 1) = horizontalCycle L + verticalCycle L := by
    simp [straightCycle]
  refine ⟨?_, ?_⟩
  · simp only [cheapestDomainWall, domainWallFreeEnergy]
    refine min_rec' (· ∈ _) (hmem _ (by decide) _ hh) ?_
    exact min_rec' (· ∈ _) (hmem _ (by decide) _ hv) (hmem _ (by decide) _ hhv)
  · rintro _ ⟨z, hz, hnot, rfl⟩
    have key : ∀ k, windH z = k.1 → windV z = k.2 →
        Real.log (randomBondPartition L (nishimoriCoupling p) (τ * bondSigns L z)) =
          Real.log (randomBondPartition L (nishimoriCoupling p)
            (τ * bondSigns L (straightCycle k))) := fun k h1 h2 => by
      rw [randomBondPartition_mul_congr _ τ ((add_mem_boundaries_iff hz (straightCycle_spec k).1).2
        ⟨h1.trans (straightCycle_spec k).2.1.symm, h2.trans (straightCycle_spec k).2.2.symm⟩)]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (windH z) with h1 | h1 <;>
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (windV z) with h2 | h2
    · exact absurd ((mem_boundaries_iff z).2 ⟨hz, h1, h2⟩) hnot
    · rw [key (0, 1) h1 h2, hv]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [key (1, 0) h1 h2, hh]
      exact min_le_left _ _
    · rw [key (1, 1) h1 h2, hhv]
      exact (min_le_right _ _).trans (min_le_right _ _)

/-- Value: at `p = 1/2` the bonds carry no energy and the domain-wall free energy vanishes. -/
theorem cheapestDomainWall_half (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    cheapestDomainWall L (1 / 2) τ = 0 := by
  simp only [cheapestDomainWall, domainWallFreeEnergy, nishimoriCoupling_half.1,
    randomBondPartition_zero, sub_self, min_self]

/-- Value: on the torus with one face a wall costs `2 β` for positive bonds, `-4 β` for negative
ones. -/
theorem cheapestDomainWall_one {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1 / 2) :
    cheapestDomainWall 1 p 1 = 2 * nishimoriCoupling p ∧
      cheapestDomainWall 1 p (-1) = -(4 * nishimoriCoupling p) := by
  have hβ := nishimoriCoupling_half.2 p h₀ h₁
  have hlog : ∀ x : ℝ, Real.log (2 * Real.exp x) = Real.log 2 + x := fun x => by
    rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp]
  simp only [cheapestDomainWall, domainWallFreeEnergy, randomBondPartition_one, hlog]
  constructor <;>
  · simp [bondSigns, horizontalCycle, verticalCycle]
    ring_nf
    grind

/-- Value: on the torus with one face the horizontal wall costs `2 β` for positive bonds and
`-2 β` for negative ones. -/
theorem domainWallFreeEnergy_one {p : ℝ} :
    domainWallFreeEnergy 1 p 1 (horizontalCycle 1) = 2 * nishimoriCoupling p ∧
      domainWallFreeEnergy 1 p (-1) (horizontalCycle 1) = -(2 * nishimoriCoupling p) := by
  have hlog : ∀ x : ℝ, Real.log (2 * Real.exp x) = Real.log 2 + x := fun x => by
    rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne', Real.log_exp]
  simp only [domainWallFreeEnergy, randomBondPartition_one, hlog]
  constructor <;>
  · simp [bondSigns, horizontalCycle]
    ring

/-- A class without the empty chain has weight tending to `0`, that of the empty chain to `1`. -/
theorem tendsto_classWeight (c : EdgeChain L) :
    Filter.Tendsto (fun p => classWeight L p (squareTorus L).boundaries c) (nhds 0)
      (nhds (if c ∈ (squareTorus L).boundaries then 1 else 0)) := by
  have hcont : Continuous fun p : ℝ => classWeight L p (squareTorus L).boundaries c := by
    refine continuous_finsetSum _ fun e _ => continuous_finsetProd _ fun i _ => ?_
    split_ifs <;> fun_prop
  convert hcont.tendsto 0 using 2
  rw [classWeight, Finset.sum_congr rfl fun e _ => bernoulliWeight_zero e, Finset.sum_ite_eq']
  simp

/-- Value: as `p` decreases to `0` the domain-wall free energy tends to infinity for positive
bonds, and to minus infinity for bonds that are negative along a nontrivial cycle. -/
theorem tendsto_cheapestDomainWall :
    Filter.Tendsto (fun p => cheapestDomainWall L p 1) (nhdsWithin 0 (Set.Ioi 0))
        Filter.atTop ∧
      Filter.Tendsto (fun p => cheapestDomainWall L p (bondSigns L (horizontalCycle L)))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hev : ∀ᶠ p : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < p ∧ p < 1 :=
    Filter.Eventually.and (eventually_mem_nhdsWithin)
      (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))
  have hdiv : ∀ c d : EdgeChain L, c ∈ (squareTorus L).boundaries →
      d ∉ (squareTorus L).boundaries →
      Filter.Tendsto (fun p => Real.log (classWeight L p (squareTorus L).boundaries c) -
        Real.log (classWeight L p (squareTorus L).boundaries d))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    intro c d hc hd
    have h1 := ((tendsto_classWeight c).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).log (by rw [if_pos hc]; norm_num)
    have h2 : Filter.Tendsto (fun p => Real.log (classWeight L p (squareTorus L).boundaries d))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa [hd] using (tendsto_classWeight d).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      · exact hev.mono fun p hp => classWeight_pos hp.1 hp.2 _ _
    exact (h1.add_atTop (Filter.tendsto_neg_atBot_atTop.comp h2)).congr fun p => rfl
  constructor
  · refine Filter.tendsto_atTop.2 fun M => ?_
    have key : ∀ z : EdgeChain L, z ∉ (squareTorus L).boundaries →
        ∀ᶠ p in nhdsWithin 0 (Set.Ioi 0), M ≤
          Real.log (randomBondPartition L (nishimoriCoupling p) 1) -
            Real.log (randomBondPartition L (nishimoriCoupling p) (1 * bondSigns L z)) := by
      intro z hz
      filter_upwards [Filter.tendsto_atTop.1 (hdiv 0 z (Submodule.zero_mem _) hz) M, hev]
        with p hp hp'
      rwa [← (bondSigns_zero_one (L := L)).1, log_randomBondPartition_sub hp'.1 hp'.2, zero_add]
    filter_upwards [eventually_all.2 fun z : EdgeChain L => eventually_imp_distrib_left.2 (key z)]
      with p hp
    obtain ⟨z, -, hz, hr⟩ := (isLeast_cheapestDomainWall (L := L) p 1).1
    exact hr ▸ hp z hz
  · refine Filter.tendsto_atBot.2 fun M => ?_
    obtain ⟨hh, -⟩ := horizontal_verticalCycle (L := L)
    have hnot : horizontalCycle L ∉ (squareTorus L).boundaries := fun h =>
      one_ne_zero (hh.2.1.symm.trans ((mem_boundaries_iff _).1 h).2.1)
    filter_upwards [Filter.tendsto_atTop.1 (hdiv 0 _ (Submodule.zero_mem _) hnot) (-M), hev]
      with p hp hp'
    refine ((isLeast_cheapestDomainWall p _).2 ⟨_, hh.1, hnot, rfl⟩).trans ?_
    rw [log_randomBondPartition_sub hp'.1 hp'.2,
      show horizontalCycle L + horizontalCycle L = 0 from ZModModule.add_self _]
    linarith

/-! ### Decoders and their failure probability -/

/-- The probability that a function from chains of vertices to chains of edges corrects the errors
seen through their boundary. -/
noncomputable def successX (p : ℝ) (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) : ℝ :=
  ∑ e : EdgeChain L with e + D ((squareTorus L).boundary e) ∈ (squareTorus L).boundaries,
    bernoulliWeight p e

/-- A decoder of coboundaries moved across the lattice to a decoder of boundaries. -/
def crossDecoder (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    (ZMod L × ZMod L → ZMod 2) → EdgeChain L :=
  fun d => crossChain (D fun f => d (-f))

omit [NeZero L] in
/-- A decoder moved across the lattice twice is the decoder. -/
theorem crossDecoder_crossDecoder (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    crossDecoder (crossDecoder D) = D :=
  funext fun d => by
    simp only [crossDecoder, crossChain_crossChain]
    exact congrArg D (funext fun f => congrArg d (neg_neg f))

/-- A decoder of boundaries moved across the lattice answers every coboundary. -/
theorem dual_boundary_crossDecoder {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (hD : ∀ e, (squareTorus L).boundary (D ((squareTorus L).boundary e)) =
      (squareTorus L).boundary e) (e : EdgeChain L) :
    (squareTorus L).dual.boundary (crossDecoder D ((squareTorus L).dual.boundary e)) =
      (squareTorus L).dual.boundary e := by
  funext f
  have hv := congrFun (hD (crossChain e)) (-f)
  rw [boundary_crossChain, neg_neg] at hv
  rw [crossDecoder, dual_boundary_crossChain, ← hv,
    show (fun g => (squareTorus L).dual.boundary e (-g)) =
      (squareTorus L).boundary (crossChain e) from
      funext fun g => (boundary_crossChain e g).symm]

/-- Crossing keeps the probability of a chain. -/
theorem bernoulliWeight_crossChain (p : ℝ) (e : EdgeChain L) :
    bernoulliWeight p (crossChain e) = bernoulliWeight p e := by
  have h : Function.Involutive fun e : ZMod L × ZMod L × Fin 2 => (-e.1, -e.2.1, e.2.2.rev) :=
    fun e => by simp
  exact Fintype.prod_equiv (Function.Involutive.toPerm _ h) _ _ fun i => rfl

/-- The probability of correcting the errors seen through their coboundary. -/
theorem successX_crossDecoder (p : ℝ) (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    successX p (crossDecoder D) = ∑ e : EdgeChain L
      with e + D ((squareTorus L).dual.boundary e) ∈ (squareTorus L).dual.boundaries,
        bernoulliWeight p e := by
  rw [successX, Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv
    (⟨crossChain, crossChain, crossChain_crossChain, crossChain_crossChain⟩ :
      EdgeChain L ≃ EdgeChain L) _ _ fun e => ?_).symm
  simp only [Equiv.coe_fn_mk, bernoulliWeight_crossChain, crossDecoder]
  rw [show (fun f => (squareTorus L).boundary (crossChain e) (-f)) =
      (squareTorus L).dual.boundary e from funext fun f => by rw [boundary_crossChain, neg_neg],
    ← crossChain_add, crossChain_mem_boundaries_iff]

/-- Property: a pair fails unless both of its decoders succeed, and they succeed independently. -/
theorem perfectSyndromeFailureProbability_eq (p : ℝ)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L p DX DZ =
      1 - successX p DX * successX p (crossDecoder DZ) := by
  have h1 : ∑ E : EdgeChain L × EdgeChain L, bernoulliWeight p E.1 * bernoulliWeight p E.2 =
      1 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  rw [successX_crossDecoder, successX, Finset.sum_mul_sum, ← Finset.sum_product', eq_sub_iff_add_eq,
    ← h1, perfectSyndromeFailureProbability]
  conv_rhs => rw [← Finset.sum_filter_not_add_sum_filter Finset.univ fun E : EdgeChain L ×
    EdgeChain L => E.1 + DX ((squareTorus L).boundary E.1) ∈ (squareTorus L).boundaries ∧
      E.2 + DZ ((squareTorus L).dual.boundary E.2) ∈ (squareTorus L).dual.boundaries]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨a, b⟩
  simp

/-- Example: there are decoders, choosing some chain with the given syndrome. -/
theorem exists_isPerfectSyndromeDecoder : ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ :=
  ⟨Function.invFun (squareTorus L).boundary, Function.invFun (squareTorus L).dual.boundary,
    fun e => Function.invFun_eq ⟨e, rfl⟩, fun e => Function.invFun_eq ⟨e, rfl⟩⟩

/-- Non-example: answering with no correction on either side is no decoder, for `L ≥ 2`. -/
theorem not_isPerfectSyndromeDecoder_zero (hL : 2 ≤ L) :
    ¬IsPerfectSyndromeDecoder L (fun _ => 0) (fun _ => 0) := by
  intro h
  have h1 := congrFun (h.1 (Pi.single (0, 0, 0) 1)) (0, 0)
  rw [map_zero, Pi.zero_apply, boundary_apply, dotProduct_single, mul_one] at h1
  exact (starVec_apply_zero_eq_zero_iff L hL (0, 0) 0 0).1 h1.symm (Or.inl rfl)

/-- Example: there is a decoder for every size of the torus. -/
theorem nonempty_decoderPair : Nonempty (DecoderPair L) :=
  (exists_isPerfectSyndromeDecoder (L := L)).elim fun DX ⟨DZ, h⟩ => ⟨⟨(DX, DZ), h⟩⟩

/-- Property: after the correction of a decoder no defect is left, on the lattice and on the dual
lattice. -/
theorem decoderPair_removes_defects (D : DecoderPair L) (e : EdgeChain L) :
    (squareTorus L).boundary (e + D.1.1 ((squareTorus L).boundary e)) = 0 ∧
      (squareTorus L).dual.boundary (e + D.1.2 ((squareTorus L).dual.boundary e)) = 0 := by
  rw [map_add, map_add, D.2.1 e, D.2.2 e]
  exact ⟨funext fun _ => CharTwo.add_self_eq_zero _, funext fun _ => CharTwo.add_self_eq_zero _⟩

/-- Value: the distance of the code is `L`, the fewest links of a cycle that does not bound; the
dual lattice has the same. -/
theorem isLeast_nontrivial_cycle :
    IsLeast {n | ∃ z : EdgeChain L, (squareTorus L).boundary z = 0 ∧
      z ∉ (squareTorus L).boundaries ∧ (EdgeTrail.support z).card = n} L := by
  refine ⟨⟨horizontalCycle L, straightCycles.1, straightCycles.2.2.1, ?_⟩, ?_⟩
  · have h : EdgeTrail.support (horizontalCycle L) =
        (Finset.univ : Finset (ZMod L)).image fun x => (x, 0, 0) := by
      ext ⟨x, y, d⟩
      simp [EdgeTrail.support, horizontalCycle, Prod.ext_iff, eq_comm]
    rw [h, Finset.card_image_of_injective _ fun x y h => congrArg Prod.fst h, Finset.card_univ,
      ZMod.card]
  · rintro n ⟨z, hz, hnot, rfl⟩
    exact le_card_support hz hnot

/-- Example: a pair of maps to chains of least weight is a decoder, and it restores every error of
weight below half the distance, on the lattice and on the dual lattice. -/
theorem exists_decoderPair_half_distance :
    ∃ D : DecoderPair L, ∀ e : EdgeChain L, 2 * (EdgeTrail.support e).card < L →
      e + D.1.1 ((squareTorus L).boundary e) ∈ (squareTorus L).boundaries ∧
        e + D.1.2 ((squareTorus L).dual.boundary e) ∈ (squareTorus L).dual.boundaries := by
  have hmin : ∀ d : ZMod L × ZMod L → ZMod 2, ∃ c : EdgeChain L,
      ∀ e, (squareTorus L).boundary e = d → (squareTorus L).boundary c = d ∧
        (EdgeTrail.support c).card ≤ (EdgeTrail.support e).card := by
    intro d
    rcases (Finset.univ.filter fun e => (squareTorus L).boundary e = d).eq_empty_or_nonempty with
      h | h
    · exact ⟨0, fun e he => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩)
        (by rw [h]; exact Finset.notMem_empty e)⟩
    · obtain ⟨c, hc, hle⟩ := Finset.exists_min_image _ (fun e => (EdgeTrail.support e).card) h
      exact ⟨c, fun e he => ⟨(Finset.mem_filter.1 hc).2, hle e (by simp [he])⟩⟩
  choose D hD using hmin
  have hgood : ∀ e, 2 * (EdgeTrail.support e).card < L →
      e + D ((squareTorus L).boundary e) ∈ (squareTorus L).boundaries := fun e he => by
    by_contra hnot
    have h1 := le_card_support (z := e + D ((squareTorus L).boundary e))
      (by rw [map_add, (hD _ e rfl).1, ZModModule.add_self]) hnot
    rw [support_add_eq] at h1
    have h2 := h1.trans ((Finset.card_le_card Finset.symmDiff_subset_union).trans
      (Finset.card_union_le _ _))
    have := (hD _ e rfl).2
    omega
  have hneg : ∀ e, (fun g => (squareTorus L).dual.boundary e (-g)) =
      (squareTorus L).boundary (crossChain e) :=
    fun e => funext fun g => (boundary_crossChain e g).symm
  have hcard : ∀ e : EdgeChain L,
      (EdgeTrail.support (crossChain e)).card = (EdgeTrail.support e).card := fun e => by
    have hinv : Function.Involutive fun e : ZMod L × ZMod L × Fin 2 =>
        (-e.1, -e.2.1, e.2.2.rev) := fun e => by simp
    refine Finset.card_equiv hinv.toPerm fun i => ?_
    simp only [EdgeTrail.support, Function.Involutive.coe_toPerm]
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩,
      fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩⟩
  have hDZ := dual_boundary_crossDecoder (D := D) fun e => (hD _ e rfl).1
  refine ⟨⟨(D, crossDecoder D), fun e => (hD _ e rfl).1, hDZ⟩, fun e he => ⟨hgood e he, ?_⟩⟩
  show e + crossDecoder D ((squareTorus L).dual.boundary e) ∈ _
  rw [← crossChain_mem_boundaries_iff, crossChain_add, crossDecoder, crossChain_crossChain, hneg]
  exact hgood _ (by rwa [hcard])

/-- Non-example: for `L ≥ 2` the pair of zero maps, which leaves every defect, is no decoder. -/
theorem decoderPair_ne_zero (hL : 2 ≤ L) (D : DecoderPair L) :
    D.1 ≠ (fun _ => 0, fun _ => 0) := fun h => not_isPerfectSyndromeDecoder_zero hL (by
  have := D.2
  rwa [h] at this)

/-- Value: for `L ≥ 2` the decoders are fewer than all pairs of maps, of which there are
`(2 ^ (2 L²)) ^ (2 · 2 ^ L²)`: one of the `2 ^ (2 L²)` chains for each of the `2 ^ L²` sets of
sites on the lattice and for each on the dual lattice. -/
theorem card_decoderPair_lt (hL : 2 ≤ L) :
    Nat.card (DecoderPair L) < (2 ^ (2 * L ^ 2)) ^ (2 * 2 ^ L ^ 2) := by
  have hlt : Nat.card (DecoderPair L) <
      Nat.card (((ZMod L × ZMod L → ZMod 2) → ZMod L × ZMod L × Fin 2 → ZMod 2) ×
        ((ZMod L × ZMod L → ZMod 2) → ZMod L × ZMod L × Fin 2 → ZMod 2)) := by
    exact Finite.card_subtype_lt (x := (fun _ => 0, fun _ => 0))
      (not_isPerfectSyndromeDecoder_zero hL)
  refine hlt.trans_le (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
  ring_nf

/-- Property: any two maps that obey the law of a decoder make one. -/
theorem exists_decoderPair_iff (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    (∃ D : DecoderPair L, D.1 = (DX, DZ)) ↔ IsPerfectSyndromeDecoder L DX DZ :=
  ⟨fun ⟨D, h⟩ => by have := D.2; rwa [h] at this, fun h => ⟨⟨(DX, DZ), h⟩, rfl⟩⟩

/-- A decoder moved across the lattice answers each boundary with a chain of that boundary. -/
theorem boundary_crossDecoder {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (h : IsPerfectSyndromeDecoder L DX DZ) (e : EdgeChain L) :
    (squareTorus L).boundary (crossDecoder DZ ((squareTorus L).boundary e)) =
      (squareTorus L).boundary e := by
  funext v
  have h2 := congrFun (h.2 (crossChain e)) (-v)
  rw [dual_boundary_crossChain, neg_neg] at h2
  rw [crossDecoder, boundary_crossChain, ← h2,
    show (fun f => (squareTorus L).boundary e (-f)) =
      (squareTorus L).dual.boundary (crossChain e) from
      funext fun f => (dual_boundary_crossChain e f).symm]

/-- Value: a decoder is a free choice of a map for the lattice and one for the dual lattice, and
each of the two lattices has as many maps as the other. -/
theorem card_decoderPair_eq_sq :
    Nat.card (DecoderPair L) = Nat.card {DX : (ZMod L × ZMod L → ZMod 2) → EdgeChain L //
      ∀ e, (squareTorus L).boundary (DX ((squareTorus L).boundary e)) =
        (squareTorus L).boundary e} ^ 2 := by
  let e₁ : DecoderPair L ≃
      {DX : (ZMod L × ZMod L → ZMod 2) → EdgeChain L //
        ∀ e, (squareTorus L).boundary (DX ((squareTorus L).boundary e)) =
          (squareTorus L).boundary e} ×
      {DX : (ZMod L × ZMod L → ZMod 2) → EdgeChain L //
        ∀ e, (squareTorus L).boundary (DX ((squareTorus L).boundary e)) =
          (squareTorus L).boundary e} :=
    { toFun := fun D => (⟨D.1.1, D.2.1⟩, ⟨crossDecoder D.1.2, boundary_crossDecoder D.2⟩)
      invFun := fun A => ⟨(A.1.1, crossDecoder A.2.1), A.1.2, dual_boundary_crossDecoder A.2.2⟩
      left_inv := fun D => Subtype.ext (Prod.ext rfl (crossDecoder_crossDecoder _))
      right_inv := fun A => Prod.ext rfl (Subtype.ext (crossDecoder_crossDecoder _)) }
  rw [Nat.card_congr e₁, Nat.card_prod, sq]

/-- Value: at `p = 1/2` a decoder succeeds on one side with probability `1/4`, the four classes
with a given syndrome being equally likely. -/
theorem successX_half {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (hD : ∀ e, (squareTorus L).boundary (D ((squareTorus L).boundary e)) =
      (squareTorus L).boundary e) :
    successX (1 / 2) D = 1 / 4 := by
  have hw : ∀ e : EdgeChain L, bernoulliWeight (1 / 2) e =
      (1 / 2 : ℝ) ^ Fintype.card (ZMod L × ZMod L × Fin 2) := fun e => by
    rw [bernoulliWeight, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ => by norm_num
  set g : EdgeChain L → ℝ := fun e =>
    if e + D ((squareTorus L).boundary e) ∈ (squareTorus L).boundaries then
      (1 / 2 : ℝ) ^ Fintype.card (ZMod L × ZMod L × Fin 2) else 0 with hg
  have hS : successX (1 / 2) D = ∑ e, g e := by
    simp only [successX, Finset.sum_filter, hw, hg]
  have hk : ∀ k : ZMod 2 × ZMod 2, ∑ e, g (e + straightCycle k) = ∑ e, g e := fun k =>
    Fintype.sum_equiv (Equiv.addRight (straightCycle k)) _ _ fun e => rfl
  have hone : ∀ e, ∑ k, g (e + straightCycle k) =
      (1 / 2 : ℝ) ^ Fintype.card (ZMod L × ZMod L × Fin 2) := fun e => by
    set r := e + D ((squareTorus L).boundary e) with hr
    have hr0 : (squareTorus L).boundary r = 0 := by
      rw [hr, map_add, hD, ZModModule.add_self]
    rw [Fintype.sum_eq_single (windH r, windV r)]
    · rw [hg]
      dsimp only
      rw [if_pos]
      rw [map_add, (straightCycle_spec _).1, add_zero, add_right_comm, ← hr]
      exact (add_mem_boundaries_iff hr0 (straightCycle_spec (windH r, windV r)).1).2
        ⟨(straightCycle_spec (L := L) (windH r, windV r)).2.1.symm,
          (straightCycle_spec (L := L) (windH r, windV r)).2.2.symm⟩
    · intro k hk
      rw [hg]
      dsimp only
      rw [if_neg]
      rw [map_add, (straightCycle_spec _).1, add_zero, add_right_comm, ← hr,
        add_mem_boundaries_iff hr0 (straightCycle_spec _).1, (straightCycle_spec _).2.1,
        (straightCycle_spec _).2.2]
      exact fun h => hk (Prod.ext h.1.symm h.2.symm)
  have h4 : 4 * ∑ e, g e = 1 := by
    calc 4 * ∑ e, g e = ∑ k : ZMod 2 × ZMod 2, ∑ e, g (e + straightCycle k) := by
          simp [hk, Fintype.card_prod, ZMod.card]
      _ = ∑ e, ∑ k, g (e + straightCycle k) := Finset.sum_comm
      _ = 1 := by
          rw [Finset.sum_congr rfl fun e _ => (hone e).trans (hw e).symm]
          exact sum_bernoulliWeight _
  rw [hS]
  linarith

/-- Value: at `p = 1/2` every decoder fails with probability `15/16`. -/
theorem perfectSyndromeFailureProbability_half
    {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L} (h : IsPerfectSyndromeDecoder L DX DZ) :
    perfectSyndromeFailureProbability L (1 / 2) DX DZ = 15 / 16 := by
  rw [perfectSyndromeFailureProbability_eq, successX_half h.1,
    successX_half (boundary_crossDecoder h)]
  norm_num

/-- Value: without noise a pair fails exactly when its answers to the empty syndromes are not
both homologically trivial. -/
theorem perfectSyndromeFailureProbability_zero
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L 0 DX DZ =
      if DX 0 ∈ (squareTorus L).boundaries ∧ DZ 0 ∈ (squareTorus L).dual.boundaries then 0
      else 1 := by
  rw [perfectSyndromeFailureProbability_eq, successX_crossDecoder, successX]
  simp only [bernoulliWeight_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
    true_and, map_zero, zero_add]
  split_ifs <;> simp_all

/-- Property: the failure probability lies in `[0, 1]` when `p` does. -/
theorem perfectSyndromeFailureProbability_mem {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    perfectSyndromeFailureProbability L p DX DZ ∈ Set.Icc 0 1 := by
  have hw : ∀ e : EdgeChain L, 0 ≤ bernoulliWeight p e := bernoulliWeight_nonneg h₀ h₁
  refine ⟨Finset.sum_nonneg fun E _ => mul_nonneg (hw _) (hw _), ?_⟩
  rw [perfectSyndromeFailureProbability_eq, sub_le_self_iff]
  exact mul_nonneg (Finset.sum_nonneg fun e _ => hw e) (Finset.sum_nonneg fun e _ => hw e)

/-- Property: the least failure probability is attained and bounds that of every decoder from
below. -/
theorem isLeast_optimalFailureProbability (p : ℝ) :
    IsLeast {r | ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ ∧
      perfectSyndromeFailureProbability L p DX DZ = r} (optimalFailureProbability L p) := by
  have hfin : {r | ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ ∧
      perfectSyndromeFailureProbability L p DX DZ = r}.Finite := by
    refine (Set.finite_range fun D : ((ZMod L × ZMod L → ZMod 2) → EdgeChain L) ×
      ((ZMod L × ZMod L → ZMod 2) → EdgeChain L) =>
        perfectSyndromeFailureProbability L p D.1 D.2).subset ?_
    rintro r ⟨DX, DZ, -, rfl⟩
    exact ⟨(DX, DZ), rfl⟩
  obtain ⟨DX, DZ, h⟩ := exists_isPerfectSyndromeDecoder (L := L)
  have hne : {r | ∃ DX DZ, IsPerfectSyndromeDecoder L DX DZ ∧
      perfectSyndromeFailureProbability L p DX DZ = r}.Nonempty := ⟨_, DX, DZ, h, rfl⟩
  exact ⟨hne.csInf_mem hfin, fun r hr => csInf_le hfin.bddBelow hr⟩

/-- A function from syndromes to chains can be changed so that it answers every syndrome with a
chain of that syndrome, and it then succeeds wherever it did before. -/
theorem exists_answers_syndromes {E S : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup S] [Module (ZMod 2) S] (f : E →ₗ[ZMod 2] S) {B : Submodule (ZMod 2) E}
    (hB : B ≤ LinearMap.ker f) (D : S → E) :
    ∃ D' : S → E, (∀ e, f (D' (f e)) = f e) ∧ ∀ e, e + D (f e) ∈ B → e + D' (f e) ∈ B := by
  refine ⟨fun s => if f (D s) = s then D s else Function.invFun f s, fun e => ?_, fun e he => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact Function.invFun_eq ⟨e, rfl⟩
  · have h : f e + f (D (f e)) = 0 := by rw [← map_add]; exact hB he
    dsimp only
    rwa [if_pos ((eq_neg_of_add_eq_zero_right h).trans (ZModModule.neg_eq_self _))]

/-- Property: no pair of functions from syndromes to chains, decoder or not, fails less often than
the best decoder. -/
theorem optimalFailureProbability_le_of_maps {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1)
    (DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    optimalFailureProbability L p ≤ perfectSyndromeFailureProbability L p DX DZ := by
  obtain ⟨DX', hX, hX'⟩ := exists_answers_syndromes (squareTorus L).boundary
    (HomologyTest.boundaries_le_ker _) DX
  obtain ⟨DZ', hZ, hZ'⟩ := exists_answers_syndromes (squareTorus L).dual.boundary
    (HomologyTest.boundaries_le_ker _) DZ
  refine ((isLeast_optimalFailureProbability p).2 ⟨DX', DZ', ⟨hX, hZ⟩, rfl⟩).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun E hE => ?_) fun E _ _ =>
      mul_nonneg (bernoulliWeight_nonneg h₀ h₁ _) (bernoulliWeight_nonneg h₀ h₁ _))
  rw [Finset.mem_filter] at hE ⊢
  exact ⟨hE.1, fun h => hE.2 ⟨hX' _ h.1, hZ' _ h.2⟩⟩

/-- Value: the least failure probability is `0` without noise and `15/16` at `p = 1/2`. -/
theorem optimalFailureProbability_values :
    optimalFailureProbability L 0 = 0 ∧ optimalFailureProbability L (1 / 2) = 15 / 16 := by
  constructor
  · refine le_antisymm ?_ ?_
    · obtain ⟨DX, DZ, h⟩ := exists_isPerfectSyndromeDecoder (L := L)
      refine (isLeast_optimalFailureProbability 0).2 ⟨Function.update DX 0 0,
        Function.update DZ 0 0, ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
      · by_cases he : (squareTorus L).boundary e = 0
        · rw [he, Function.update_self, map_zero]
        · rw [Function.update_of_ne he, h.1]
      · by_cases he : (squareTorus L).dual.boundary e = 0
        · rw [he, Function.update_self, map_zero]
        · rw [Function.update_of_ne he, h.2]
      · rw [perfectSyndromeFailureProbability_zero, if_pos]
        simp
    · obtain ⟨DX, DZ, -, h⟩ := (isLeast_optimalFailureProbability (L := L) 0).1
      exact h ▸ (perfectSyndromeFailureProbability_mem le_rfl zero_le_one DX DZ).1
  · obtain ⟨DX, DZ, hd, h⟩ := (isLeast_optimalFailureProbability (L := L) (1 / 2)).1
    rw [← h, perfectSyndromeFailureProbability_half hd]

/-! ### Maximum likelihood -/

/-- Among the chains with a given syndrome one lies in a most probable class. -/
theorem exists_isMaxOn_classWeight (p : ℝ) (B : Submodule (ZMod 2) (EdgeChain L))
    (f : EdgeChain L →ₗ[ZMod 2] ZMod L × ZMod L → ZMod 2) :
    ∃ D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L, (∀ e, f (D (f e)) = f e) ∧
      ∀ e, classWeight L p B e ≤ classWeight L p B (D (f e)) := by
  have h : ∀ d, ∃ x : EdgeChain L, ∀ e, f e = d →
      f x = d ∧ classWeight L p B e ≤ classWeight L p B x := fun d => by
    rcases (Finset.univ.filter fun e => f e = d).eq_empty_or_nonempty with h | h
    · exact ⟨0, fun e he => absurd h (Finset.nonempty_iff_ne_empty.1 ⟨e, by simp [he]⟩)⟩
    · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image _ (classWeight L p B) h
      exact ⟨x, fun e he => ⟨(Finset.mem_filter.1 hx).2, hmax e (by simp [he])⟩⟩
  choose D hD using h
  exact ⟨D, fun e => (hD _ e rfl).1, fun e => (hD _ e rfl).2⟩

/-- Example: there are maximum-likelihood decoders at every `p`. -/
theorem exists_isMaximumLikelihoodDecoder (p : ℝ) :
    ∃ DX DZ, IsMaximumLikelihoodDecoder L p DX DZ := by
  obtain ⟨DX, hX, hX'⟩ :=
    exists_isMaxOn_classWeight p (squareTorus L).boundaries (squareTorus L).boundary
  obtain ⟨DZ, hZ, hZ'⟩ :=
    exists_isMaxOn_classWeight p (squareTorus L).dual.boundaries (squareTorus L).dual.boundary
  exact ⟨DX, DZ, ⟨hX, hZ⟩, hX', hZ'⟩

/-- Non-example: without noise a decoder that answers the empty syndrome with a nontrivial cycle
is not a maximum-likelihood decoder. -/
theorem not_isMaximumLikelihoodDecoder {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (h : DX 0 = horizontalCycle L) : ¬IsMaximumLikelihoodDecoder L 0 DX DZ := by
  rintro ⟨-, hX, -⟩
  have h1 := hX 0
  rw [map_zero, h] at h1
  have h0 : ∀ c : EdgeChain L, classWeight L 0 (squareTorus L).boundaries c =
      if c ∈ (squareTorus L).boundaries then 1 else 0 := fun c => by
    rw [classWeight, Finset.sum_congr rfl fun e _ => bernoulliWeight_zero e, Finset.sum_ite_eq']
    simp
  rw [h0, h0, if_pos (Submodule.zero_mem _), if_neg fun hm =>
    one_ne_zero ((horizontal_verticalCycle (L := L)).1.2.1.symm.trans
      ((mem_boundaries_iff _).1 hm).2.1)] at h1
  linarith

/-- Non-example: a maximum-likelihood decoder is in particular a decoder, so the trivial pair is
none, for `L ≥ 2`. -/
theorem not_isMaximumLikelihoodDecoder_zero (hL : 2 ≤ L) (p : ℝ) :
    ¬IsMaximumLikelihoodDecoder L p (fun _ => 0) (fun _ => 0) :=
  fun h => not_isPerfectSyndromeDecoder_zero hL h.1

/-- Property: every decoder is a maximum-likelihood decoder at `p = 1/2`. -/
theorem isMaximumLikelihoodDecoder_half
    {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L} (h : IsPerfectSyndromeDecoder L DX DZ) :
    IsMaximumLikelihoodDecoder L (1 / 2) DX DZ := by
  have hw : ∀ B : Submodule (ZMod 2) (EdgeChain L), ∀ c d,
      classWeight L (1 / 2) B c = classWeight L (1 / 2) B d := fun B c d => by
    simp only [classWeight, Finset.sum_filter]
    refine Fintype.sum_equiv (Equiv.addRight (c + d)) _ _ fun e => ?_
    rw [Equiv.coe_addRight, add_assoc e, add_assoc c, ZModModule.add_self, add_zero]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by norm_num
  exact ⟨h, fun e => (hw _ _ _).le, fun e => (hw _ _ _).le⟩

/-- Choosing a chain of heaviest class for every syndrome succeeds at least as often as any other
choice. -/
theorem sum_success_le_of_isMax (p : ℝ) (B : Submodule (ZMod 2) (EdgeChain L))
    (f : EdgeChain L →ₗ[ZMod 2] ZMod L × ZMod L → ZMod 2) (hB : ∀ z ∈ B, f z = 0)
    {D D' : (ZMod L × ZMod L → ZMod 2) → EdgeChain L} (hD : ∀ e, f (D (f e)) = f e)
    (hD' : ∀ e, f (D' (f e)) = f e)
    (hmax : ∀ e, classWeight L p B e ≤ classWeight L p B (D' (f e))) :
    ∑ e : EdgeChain L with e + D (f e) ∈ B, bernoulliWeight p e ≤
      ∑ e : EdgeChain L with e + D' (f e) ∈ B, bernoulliWeight p e := by
  have key : ∀ D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L, (∀ e, f (D (f e)) = f e) →
      ∑ e : EdgeChain L with e + D (f e) ∈ B, bernoulliWeight p e =
        ∑ s ∈ Finset.univ.image f, classWeight L p B (D s) := fun D hD => by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image f) (g := f)
      fun e _ => Finset.mem_image_of_mem _ (Finset.mem_univ e)]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨e₀, -, rfl⟩ := Finset.mem_image.1 hs
    rw [classWeight]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, he⟩
      rwa [he] at h
    · intro h
      have he : f e = f e₀ := by
        have h0 := hB _ h
        rw [map_add, hD] at h0
        exact (eq_neg_of_add_eq_zero_left h0).trans (ZModModule.neg_eq_self _)
      exact ⟨by rwa [he], he⟩
  rw [key D hD, key D' hD']
  refine Finset.sum_le_sum fun s hs => ?_
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
  have h := hmax (D (f e))
  rwa [hD] at h

/-- Property: every maximum-likelihood decoder attains the least failure probability. -/
theorem perfectSyndromeFailureProbability_of_isMaximumLikelihood {p : ℝ} (h₀ : 0 ≤ p)
    (h₁ : p ≤ 1) {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (h : IsMaximumLikelihoodDecoder L p DX DZ) :
    perfectSyndromeFailureProbability L p DX DZ = optimalFailureProbability L p := by
  obtain ⟨⟨DX', DZ', hd, hr⟩, hlow⟩ := isLeast_optimalFailureProbability (L := L) p
  refine le_antisymm ?_ (hlow ⟨DX, DZ, h.1, rfl⟩)
  rw [← hr, perfectSyndromeFailureProbability_eq, perfectSyndromeFailureProbability_eq]
  have hX : successX p DX' ≤ successX p DX :=
    sum_success_le_of_isMax p _ (squareTorus L).boundary
      (fun z hz => ((mem_boundaries_iff z).1 hz).1) hd.1 h.1.1 h.2.1
  have hZ : successX p (crossDecoder DZ') ≤ successX p (crossDecoder DZ) := by
    rw [successX_crossDecoder, successX_crossDecoder]
    exact sum_success_le_of_isMax p _ (squareTorus L).dual.boundary
      (fun z hz => LinearMap.mem_ker.1 (HomologyTest.boundaries_le_ker _ hz)) hd.2 h.1.2 h.2.2
  have h0 : ∀ D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L, 0 ≤ successX p D := fun D =>
    Finset.sum_nonneg fun e _ => bernoulliWeight_nonneg h₀ h₁ e
  linarith [mul_le_mul hX hZ (h0 _) (h0 DX)]

/-! ### Decoding at a small error probability -/

open EdgeTrail (IsWalk IsCycle chain support chainWeight)

/-- Property: for `p ≤ 1/256` some decoder of boundaries fails with probability at most
`2 L² 2⁻ᴸ`. -/
theorem exists_successX_ge {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 256) :
    ∃ D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L,
      (∀ e, (squareTorus L).boundary (D ((squareTorus L).boundary e)) =
        (squareTorus L).boundary e) ∧
      1 - 2 * (L : ℝ) ^ 2 * (1 / 2) ^ L ≤ successX p D := by
  have h : ∀ d, ∃ x : EdgeChain L, ∀ e, (squareTorus L).boundary e = d →
      (squareTorus L).boundary x = d ∧ (support x).card ≤ (support e).card := fun d => by
    rcases (Finset.univ.filter fun e : EdgeChain L =>
      (squareTorus L).boundary e = d).eq_empty_or_nonempty with h | h
    · exact ⟨0, fun e he => absurd h (Finset.nonempty_iff_ne_empty.1 ⟨e, by simp [he]⟩)⟩
    · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun x => (support x).card) h
      exact ⟨x, fun e he => ⟨(Finset.mem_filter.1 hx).2, hmin e (by simp [he])⟩⟩
  choose D hD using h
  refine ⟨D, fun e => (hD _ e rfl).1, ?_⟩
  have hsplit : successX p D + ∑ e : EdgeChain L
      with e + D ((squareTorus L).boundary e) ∉ (squareTorus L).boundaries,
        bernoulliWeight p e = 1 := by
    rw [successX, Finset.sum_filter_add_sum_filter_not, sum_bernoulliWeight]
  suffices hf : ∑ e : EdgeChain L
      with e + D ((squareTorus L).boundary e) ∉ (squareTorus L).boundaries,
        bernoulliWeight p e ≤ 2 * (L : ℝ) ^ 2 * (1 / 2) ^ L by linarith
  simp only [bernoulliWeight_eq_chainWeight]
  rw [← Finset.sum_image (g := support) fun a _ b _ hab => by
    rw [← EdgeTrail.chain_support a, hab, EdgeTrail.chain_support]]
  refine sum_chainWeight_le h₀ h₁ _ fun E hE => ?_
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hE
  set C := support (D ((squareTorus L).boundary e)) with hC
  have hr : (squareTorus L).boundary (e + D ((squareTorus L).boundary e)) = 0 := by
    rw [map_add, (hD _ e rfl).1, ZModModule.add_self]
  obtain ⟨v, l, hw, hl, hlen, hsub⟩ := exists_long_trail hr (Finset.mem_filter.1 he).2
  refine ⟨v, l, hw, hl, hlen, EdgeTrail.card_le_two_mul_card_inter (C := C) ?_ (hw.isCycle hl) ?_⟩
  · intro T hT
    rw [hC, ← EdgeTrail.support_chain T, ← support_add_eq]
    refine (hD _ _ ?_).2
    rw [map_add, (hD _ e rfl).1, (isCycle_iff T).1 hT, add_zero]
  · rwa [hC, ← support_add_eq]

/-- The bound of the Peierls count tends to zero. -/
theorem tendsto_peierls_bound :
    Filter.Tendsto (fun n : ℕ => 2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 2))
      Filter.atTop (nhds 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := (1 / 2 : ℝ))
    (by norm_num)).comp (Filter.tendsto_add_atTop_nat 2)
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  exact h2.congr fun n => (mul_assoc _ _ _).symm

/-- A class is `exp M` times less likely than another only where a decoder fails, up to the
factor `1 + exp M`. -/
theorem sum_unclear_le {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (M : ℝ) {z : EdgeChain L}
    (hz : (squareTorus L).boundary z = 0) (hnot : z ∉ (squareTorus L).boundaries)
    (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    ∑ c : EdgeChain L with classWeight L p (squareTorus L).boundaries c ≤
        Real.exp M * classWeight L p (squareTorus L).boundaries (c + z),
      bernoulliWeight p c ≤ (1 + Real.exp M) * (1 - successX p D) := by
  set good : EdgeChain L → Prop := fun c =>
    c + D ((squareTorus L).boundary c) ∈ (squareTorus L).boundaries with hgood
  set G := Finset.univ.filter fun c => good c ∧ classWeight L p (squareTorus L).boundaries c ≤
    Real.exp M * classWeight L p (squareTorus L).boundaries (c + z) with hG
  set N : ℝ := (((Finset.univ.filter fun b : EdgeChain L =>
    b ∈ (squareTorus L).boundaries).card : ℕ) : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, by simp⟩)
  have hbd : ∀ {b : EdgeChain L}, b ∈ (squareTorus L).boundaries → ∀ c,
      (squareTorus L).boundary (c + b) = (squareTorus L).boundary c := fun hb c => by
    rw [map_add, ((mem_boundaries_iff _).1 hb).1, add_zero]
  have hinv : ∀ {b : EdgeChain L}, b ∈ (squareTorus L).boundaries → ∀ c, c + b ∈ G ↔ c ∈ G := by
    intro b hb c
    simp only [hG, hgood, Finset.mem_filter, Finset.mem_univ, true_and, hbd hb,
      classWeight_add p _ hb]
    rw [add_right_comm c b z, classWeight_add p _ hb, add_right_comm c b,
      Submodule.add_mem_iff_left _ hb]
  have hregroup : ∀ w : EdgeChain L, ∑ c ∈ G, classWeight L p (squareTorus L).boundaries (c + w) =
      N * ∑ c ∈ G, bernoulliWeight p (c + w) := by
    intro w
    have hexp : ∀ c, classWeight L p (squareTorus L).boundaries (c + w) =
        ∑ b : EdgeChain L with b ∈ (squareTorus L).boundaries,
          bernoulliWeight p (c + b + w) := fun c => by
      rw [classWeight, Finset.sum_filter, Finset.sum_filter]
      refine (Fintype.sum_equiv (Equiv.addLeft (c + w)) _ _ fun b => ?_).symm
      refine if_congr ?_ (congrArg _ (add_right_comm c b w)) rfl
      show b ∈ _ ↔ c + w + b + (c + w) ∈ _
      rw [show c + w + b + (c + w) = b by rw [add_comm, ← add_assoc, ZModModule.add_self, zero_add]]
    simp only [hexp]
    rw [Finset.sum_comm, hN, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => ?_
    exact Finset.sum_equiv (Equiv.addRight b) (fun c => by
      simp [hinv (Finset.mem_filter.1 hb).2]) fun c _ => rfl
  have hstep : ∑ c ∈ G, bernoulliWeight p c ≤
      Real.exp M * ∑ c ∈ G, bernoulliWeight p (c + z) := by
    refine le_of_mul_le_mul_left ?_ hNpos
    have h0 := hregroup 0
    simp only [add_zero] at h0
    rw [← h0, mul_left_comm, ← hregroup, Finset.mul_sum]
    exact Finset.sum_le_sum fun c hc => (Finset.mem_filter.1 hc).2.2
  have hbad : ∀ c ∈ G, ¬good (c + z) := fun c hc h => by
    have h1 : good c := (Finset.mem_filter.1 hc).2.1
    simp only [hgood, map_add, hz, add_zero] at h h1
    rw [add_right_comm] at h
    exact hnot ((Submodule.add_mem_iff_right _ h1).1 h)
  have hfail : ∑ c : EdgeChain L with ¬good c, bernoulliWeight p c = 1 - successX p D := by
    rw [eq_sub_iff_add_eq', successX, hgood, Finset.sum_filter_add_sum_filter_not,
      sum_bernoulliWeight]
  have hw := fun c : EdgeChain L => bernoulliWeight_nonneg h₀.le h₁.le c
  have hzsum : ∑ c ∈ G, bernoulliWeight p (c + z) ≤ 1 - successX p D := by
    rw [← hfail]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (s := G.image (· + z)) (fun c hc => ?_) fun c _ _ => hw c)
    · rw [Finset.sum_image fun a _ b _ h => add_right_cancel h]
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
      simp [hbad a ha]
  calc _ ≤ ∑ c ∈ G ∪ Finset.univ.filter (fun c => ¬good c), bernoulliWeight p c :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => by
          simp only [hG, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          tauto) fun c _ _ => hw c
    _ = ∑ c ∈ G, bernoulliWeight p c + (1 - successX p D) := by
        rw [Finset.sum_union (Finset.disjoint_left.2 fun c hc => by
          simp [(Finset.mem_filter.1 hc).2.1]), hfail]
    _ ≤ _ := by
        rw [add_mul, one_mul, add_comm]
        gcongr
        exact hstep.trans (mul_le_mul_of_nonneg_left hzsum (Real.exp_pos M).le)

/-- Property: every decoder fails on a fixed share of the bonds at which the free energy is at
most `M`. -/
theorem sum_not_gt_cheapestDomainWall_le {p : ℝ} (h₀ : 0 < p) (hp : p < 1) (M : ℝ)
    (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    ∑ c : EdgeChain L with ¬M < cheapestDomainWall L p (bondSigns L c), bernoulliWeight p c ≤
      3 * ((1 + Real.exp M) * (1 - successX p D)) := by
  have hw := fun c : EdgeChain L => bernoulliWeight_nonneg h₀.le hp.le c
  set R : Finset (ZMod 2 × ZMod 2) := Finset.univ.erase 0 with hR
  have hcov : (Finset.univ.filter fun c : EdgeChain L =>
      ¬M < cheapestDomainWall L p (bondSigns L c)) ⊆ R.biUnion fun k =>
        Finset.univ.filter fun c => classWeight L p (squareTorus L).boundaries c ≤
          Real.exp M * classWeight L p (squareTorus L).boundaries (c + straightCycle k) := by
    intro c hc
    obtain ⟨z, hz, hnot, hv⟩ := (isLeast_cheapestDomainWall p (bondSigns L c)).1
    have hle : _ ≤ M := not_lt.1 (Finset.mem_filter.1 hc).2
    rw [← hv, log_randomBondPartition_sub h₀ hp] at hle
    have hk : (windH z, windV z) ≠ 0 := fun h => hnot ((mem_boundaries_iff z).2
      ⟨hz, congrArg Prod.fst h, congrArg Prod.snd h⟩)
    refine Finset.mem_biUnion.2 ⟨(windH z, windV z), by simp [hR, hk], ?_⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hz' : z + straightCycle (windH z, windV z) ∈ (squareTorus L).boundaries :=
      (add_mem_boundaries_iff hz (straightCycle_spec _).1).2
        ⟨(straightCycle_spec (L := L) (windH z, windV z)).2.1.symm,
          (straightCycle_spec (L := L) (windH z, windV z)).2.2.symm⟩
    rw [show c + straightCycle (windH z, windV z) = c + z + (z + straightCycle (windH z, windV z))
      by rw [add_assoc, ← add_assoc z, ZModModule.add_self, zero_add],
      classWeight_add p _ hz']
    have hpos := classWeight_pos h₀ hp (squareTorus L).boundaries
    rw [← Real.log_le_log_iff (hpos c) (mul_pos (Real.exp_pos M) (hpos _)),
      Real.log_mul (Real.exp_pos M).ne' (hpos _).ne', Real.log_exp]
    linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun c _ _ => hw c).trans ?_
  refine (EdgeTrail.sum_biUnion_le_sum _ _ _ hw).trans ?_
  refine (Finset.sum_le_card_nsmul R _ _ fun k hk => sum_unclear_le h₀ hp M
    (straightCycle_spec k).1 (straightCycle_notMem (Finset.ne_of_mem_erase hk)) D).trans ?_
  rw [show R.card = 3 from by rw [hR]; rfl, nsmul_eq_mul]
  norm_num

/-- Property: a decoder that picks a most probable class succeeds wherever every wall costs free
energy. -/
theorem sum_pos_cheapestDomainWall_le {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    {D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (hD : ∀ e, (squareTorus L).boundary (D ((squareTorus L).boundary e)) =
      (squareTorus L).boundary e)
    (hmax : ∀ e, classWeight L p (squareTorus L).boundaries e ≤
      classWeight L p (squareTorus L).boundaries (D ((squareTorus L).boundary e))) :
    ∑ c : EdgeChain L with 0 < cheapestDomainWall L p (bondSigns L c), bernoulliWeight p c ≤
      successX p D := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_)
    fun c _ _ => bernoulliWeight_nonneg h₀.le h₁.le c
  refine Finset.mem_filter.2 ⟨Finset.mem_univ c, ?_⟩
  by_contra hbad
  set r := c + D ((squareTorus L).boundary c) with hr
  have hr0 : (squareTorus L).boundary r = 0 := by
    rw [hr, map_add, hD, ZModModule.add_self]
  have hd := (isLeast_cheapestDomainWall p (bondSigns L c)).2 ⟨r, hr0, hbad, rfl⟩
  rw [log_randomBondPartition_sub h₀ h₁,
    show c + r = D ((squareTorus L).boundary c) by
      rw [hr, ← add_assoc, ZModModule.add_self, zero_add]] at hd
  have hlog := Real.log_le_log (classWeight_pos h₀ h₁ _ c) (hmax c)
  have := (Finset.mem_filter.1 hc).2
  linarith

/-- Property: on each torus the free energy exceeds `M` with probability close to one for
`p ≤ 1/256`. -/
theorem sum_gt_cheapestDomainWall_ge {p : ℝ} (h₀ : 0 < p) (h₁ : p ≤ 1 / 256) (M : ℝ) :
    1 - 3 * ((1 + Real.exp M) * (2 * (L : ℝ) ^ 2 * (1 / 2) ^ L)) ≤
      ∑ c : EdgeChain L with M < cheapestDomainWall L p (bondSigns L c),
        bernoulliWeight p c := by
  obtain ⟨D, -, hD⟩ := exists_successX_ge (L := L) h₀.le h₁
  have hbound := (sum_not_gt_cheapestDomainWall_le h₀ (by linarith) M D).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by linarith : 1 - successX p D ≤ 2 * (L : ℝ) ^ 2 * (1 / 2) ^ L) (by positivity))
      (by norm_num))
  have hsplit : ∑ c : EdgeChain L with M < cheapestDomainWall L p (bondSigns L c),
      bernoulliWeight p c + ∑ c : EdgeChain L with
        ¬M < cheapestDomainWall L p (bondSigns L c), bernoulliWeight p c = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_bernoulliWeight]
  linarith

/-- Property: the model is ordered as soon as the cost of the cheapest domain wall diverges in
probability, since its average over the bonds then diverges as well. -/
theorem isDomainWallOrdered_iff_inProbability {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    IsDomainWallOrdered p ↔ ∀ M : ℝ, Tendsto (fun n : ℕ => ∑ c : EdgeChain (n + 2)
      with M < cheapestDomainWall (n + 2) p (bondSigns (n + 2) c), bernoulliWeight p c)
      atTop (𝓝 1) :=
  FurtherNotions.ToricCode.isDomainWallOrdered_iff h₀ h₁

/-- Example: the model is ordered for `0 < p ≤ 1/256`. -/
theorem isNishimoriOrdered_of_le {p : ℝ} (h₀ : 0 < p) (h₁ : p ≤ 1 / 256) :
    IsDomainWallOrdered p := by
  refine (isDomainWallOrdered_iff_inProbability h₀ (by linarith)).2 fun M => ?_
  have hlim : Filter.Tendsto (fun n : ℕ => 1 - 3 * ((1 + Real.exp M) *
      (2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 2)))) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_peierls_bound.const_mul (1 + Real.exp M)).const_mul 3).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n => sum_gt_cheapestDomainWall_ge h₀ h₁ M) fun n => ?_
  exact (Finset.sum_le_univ_sum_of_nonneg fun c =>
    bernoulliWeight_nonneg h₀.le (by linarith) c).trans_eq (sum_bernoulliWeight p)

/-- Value: the ends `0` and `1` of the Nishimori line are ordered, in agreement with the limit of
the free energy of the walls there (`tendsto_cheapestDomainWall`), and no `p` beyond them is. -/
theorem isNishimoriOrdered_ends :
    IsDomainWallOrdered 0 ∧ IsDomainWallOrdered 1 ∧
      ∀ p : ℝ, IsDomainWallOrdered p → 0 ≤ p ∧ p ≤ 1 :=
  ⟨⟨⟨le_rfl, zero_le_one⟩, fun h => absurd h.1 (lt_irrefl 0)⟩,
    ⟨⟨zero_le_one, le_rfl⟩, fun h => absurd h.2 (lt_irrefl 1)⟩, fun _ h => h.1⟩

/-- Example: for `0 ≤ p ≤ 1/256` optimal decoding fails with probability tending to zero. -/
theorem tendsto_optimalFailureProbability {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1 / 256) :
    Filter.Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) Filter.atTop (nhds 0) := by
  have hle : ∀ n : ℕ, 0 ≤ optimalFailureProbability (n + 2) p ∧
      optimalFailureProbability (n + 2) p ≤
        2 * (2 * ((n + 2 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 2)) := fun n => by
    obtain ⟨DX, DZ, -, h⟩ := (isLeast_optimalFailureProbability (L := n + 2) p).1
    refine ⟨h ▸ (perfectSyndromeFailureProbability_mem h₀ (by linarith) DX DZ).1, ?_⟩
    obtain ⟨D, hD, hs⟩ := exists_successX_ge (L := n + 2) h₀ h₁
    refine ((isLeast_optimalFailureProbability p).2
      ⟨D, crossDecoder D, ⟨hD, dual_boundary_crossDecoder hD⟩, rfl⟩).trans ?_
    rw [perfectSyndromeFailureProbability_eq, crossDecoder_crossDecoder]
    have h1 : successX p D ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg fun c => bernoulliWeight_nonneg h₀ (by linarith) c).trans_eq
        (sum_bernoulliWeight p)
    nlinarith [mul_self_nonneg (1 - successX p D)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (hle n).1)
    fun n => (hle n).2
  simpa using tendsto_peierls_bound.const_mul 2

/-- Property: the weighted mean of the ratio of the weights of two classes with one syndrome is
`1`. -/
theorem sum_ratio_eq_one {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (z : EdgeChain L) :
    ∑ c : EdgeChain L, bernoulliWeight p c * (classWeight L p (squareTorus L).boundaries (c + z) /
      classWeight L p (squareTorus L).boundaries c) = 1 := by
  have h := sum_classWeight_mul (L := L) p (squareTorus L).boundaries (f := fun c =>
    classWeight L p (squareTorus L).boundaries (c + z) /
      classWeight L p (squareTorus L).boundaries c) fun b hb c => by
    rw [add_right_comm c b z, classWeight_add p _ hb, classWeight_add p _ hb]
  have h1 := sum_classWeight_mul (L := L) p (squareTorus L).boundaries (f := 1) fun _ _ _ => rfl
  simp only [Pi.one_apply, mul_one, sum_bernoulliWeight] at h1
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨0, by simp⟩).ne')
    (h.symm.trans ?_)
  rw [mul_one, ← h1, Finset.sum_congr rfl fun c _ =>
    mul_div_cancel₀ _ (classWeight_pos h₀ h₁ _ c).ne']
  exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun c => rfl

/-- Property: where the model is ordered the free energy of a domain wall, averaged over the
bonds, diverges. -/
theorem tendsto_average_of_ordered {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    (h : IsDomainWallOrdered p) :
    Filter.Tendsto (fun n : ℕ => ∑ c : EdgeChain (n + 2),
      bernoulliWeight p c * cheapestDomainWall (n + 2) p (bondSigns (n + 2) c))
      Filter.atTop Filter.atTop :=
  tendsto_atTop.2 fun M => (h.2 ⟨h₀, h₁⟩ M).1.mono fun _ => le_of_lt

/-- The cost of a domain wall averaged over the bonds, the order parameter of the source. -/
noncomputable def averageWallCost (L : ℕ) [NeZero L] (p : ℝ) (z : EdgeChain L) : ℝ :=
  ∑ c, bernoulliWeight p c * domainWallFreeEnergy L p (bondSigns L c) z

/-- Property: the average cost of a domain wall at a larger probability of negative bonds bounds the
exponential average of its cost at a smaller one, on all tori alike. -/
theorem exists_sum_exp_le {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2) :
    ∃ C > 0, ∀ (L : ℕ) [NeZero L] (z : EdgeChain L),
      ∑ c, bernoulliWeight p c * Real.exp (-domainWallFreeEnergy L p (bondSigns L c) z / C) ≤
        Real.exp (-averageWallCost L q z / C) := by
  obtain ⟨C, hC, key⟩ := exists_log_sum_ratio_le hp hpq hq
  refine ⟨C, hC, fun L _ z => ?_⟩
  have h := key L (squareTorus L).boundaries z
  have hpos := classWeight_pos (L := L) hp (by linarith) (squareTorus L).boundaries
  have hposq := classWeight_pos (L := L) (hp.trans hpq) (by linarith) (squareTorus L).boundaries
  have e1 : ∀ c, (classWeight L p (squareTorus L).boundaries (c + z) /
      classWeight L p (squareTorus L).boundaries c) ^ C⁻¹ =
        Real.exp (-domainWallFreeEnergy L p (bondSigns L c) z / C) := fun c => by
    rw [domainWallFreeEnergy, log_randomBondPartition_sub hp (by linarith),
      Real.rpow_def_of_pos (div_pos (hpos _) (hpos _)), Real.log_div (hpos _).ne' (hpos _).ne',
      neg_sub, div_eq_mul_inv]
  have e2 : ∀ c, Real.log (classWeight L q (squareTorus L).boundaries (c + z) /
      classWeight L q (squareTorus L).boundaries c) =
        -domainWallFreeEnergy L q (bondSigns L c) z := fun c => by
    rw [domainWallFreeEnergy, log_randomBondPartition_sub (hp.trans hpq) (by linarith),
      Real.log_div (hposq _).ne' (hposq _).ne', neg_sub]
  simp only [e1, e2, mul_neg, Finset.sum_neg_distrib] at h
  rw [← Real.log_le_iff_le_exp (Finset.sum_pos (fun c _ => mul_pos
    (bernoulliWeight_pos hp (by linarith) c) (Real.exp_pos _)) Finset.univ_nonempty),
    le_div_iff₀' hC]
  exact h

/-- Property: where the average cost of every domain wall around the torus diverges, the model is
ordered at every smaller probability of negative bonds. -/
theorem isNishimoriOrdered_of_averageWallCost {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1 / 2) (h : ∀ k : ZMod 2 × ZMod 2, k ≠ 0 →
      Tendsto (fun n : ℕ => averageWallCost (n + 2) q (straightCycle k)) atTop atTop) :
    IsDomainWallOrdered p := by
  obtain ⟨C, hC, key⟩ := exists_sum_exp_le hp hpq hq
  refine (isDomainWallOrdered_iff_inProbability hp (by linarith)).2 fun M => ?_
  set S : ℕ → ℝ := fun n => Real.exp (M / C) * ∑ k ∈ Finset.univ.erase (0 : ZMod 2 × ZMod 2),
    ∑ c : EdgeChain (n + 2), bernoulliWeight p c *
      Real.exp (-domainWallFreeEnergy (n + 2) p (bondSigns (n + 2) c) (straightCycle k) / C) with hS
  have hw : ∀ (n : ℕ) (c : EdgeChain (n + 2)), 0 ≤ bernoulliWeight p c :=
    fun n c => (bernoulliWeight_pos hp (by linarith) c).le
  have hS0 : Tendsto S atTop (𝓝 0) := by
    rw [← mul_zero (Real.exp (M / C)), ← Finset.sum_const_zero]
    refine (tendsto_finsetSum _ fun k hk => ?_).const_mul _
    refine squeeze_zero (fun n => Finset.sum_nonneg fun c _ => mul_nonneg (hw n c)
      (Real.exp_pos _).le) (fun n => key (n + 2) (straightCycle k)) ?_
    refine Real.tendsto_exp_atBot.comp ?_
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp ((h k (Finset.ne_of_mem_erase hk)).atTop_div_const hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hS0.const_sub 1)
    tendsto_const_nhds (fun n => ?_) fun n =>
      (Finset.sum_le_univ_sum_of_nonneg (hw n)).trans_eq (sum_bernoulliWeight p)
  simp only [hS, Finset.sum_filter]
  rw [← sum_bernoulliWeight (ι := ZMod (n + 2) × ZMod (n + 2) × Fin 2) p, Finset.sum_comm,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [← Finset.mul_sum]
  split_ifs with hc
  · exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (hw n c) (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)))
  · obtain ⟨k, hk, hle⟩ : ∃ k : ZMod 2 × ZMod 2, k ≠ 0 ∧
        domainWallFreeEnergy (n + 2) p (bondSigns (n + 2) c) (straightCycle k) ≤ M := by
      rcases min_le_iff.1 (not_lt.1 hc) with h | h
      · exact ⟨(1, 0), by decide, by simpa [straightCycle] using h⟩
      rcases min_le_iff.1 h with h | h
      · exact ⟨(0, 1), by decide, by simpa [straightCycle] using h⟩
      · exact ⟨(1, 1), by decide, by simpa [straightCycle] using h⟩
    have h1 := Finset.single_le_sum (fun k _ => (Real.exp_pos (-domainWallFreeEnergy (n + 2) p
      (bondSigns (n + 2) c) (straightCycle k) / C)).le) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    have h2 : 1 ≤ Real.exp (M / C) * Real.exp (-domainWallFreeEnergy (n + 2) p
        (bondSigns (n + 2) c) (straightCycle k) / C) := by
      rw [← Real.exp_add, ← add_div]
      exact Real.one_le_exp (div_nonneg (by linarith) hC.le)
    rw [mul_left_comm, sub_nonpos]
    exact le_mul_of_one_le_right (hw n c)
      (h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le))

/-- Link: the model is ordered exactly when nontrivial classes are negligible: the probability of
the three nontrivial classes given the syndrome of an error, averaged over the errors, tends to
zero. -/
theorem isNishimoriOrdered_iff_nontrivial_classes_negligible {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    IsDomainWallOrdered p ↔ Filter.Tendsto (fun n : ℕ => ∑ c : EdgeChain (n + 2),
      bernoulliWeight p c *
        ((classWeight (n + 2) p (squareTorus (n + 2)).boundaries (c + horizontalCycle (n + 2)) +
            classWeight (n + 2) p (squareTorus (n + 2)).boundaries (c + verticalCycle (n + 2)) +
            classWeight (n + 2) p (squareTorus (n + 2)).boundaries
              (c + (horizontalCycle (n + 2) + verticalCycle (n + 2)))) /
          (classWeight (n + 2) p (squareTorus (n + 2)).boundaries c +
            classWeight (n + 2) p (squareTorus (n + 2)).boundaries (c + horizontalCycle (n + 2)) +
            classWeight (n + 2) p (squareTorus (n + 2)).boundaries (c + verticalCycle (n + 2)) +
            classWeight (n + 2) p (squareTorus (n + 2)).boundaries
              (c + (horizontalCycle (n + 2) + verticalCycle (n + 2))))))
      Filter.atTop (nhds 0) := by
  classical
  set W : (n : ℕ) → EdgeChain (n + 2) → ℝ :=
    fun n => classWeight (n + 2) p (squareTorus (n + 2)).boundaries with hW
  set g : (n : ℕ) → EdgeChain (n + 2) → ℝ := fun n c =>
    (W n (c + horizontalCycle (n + 2)) + W n (c + verticalCycle (n + 2)) +
      W n (c + (horizontalCycle (n + 2) + verticalCycle (n + 2)))) /
    (W n c + W n (c + horizontalCycle (n + 2)) + W n (c + verticalCycle (n + 2)) +
      W n (c + (horizontalCycle (n + 2) + verticalCycle (n + 2)))) with hg
  have hpos : ∀ (n : ℕ) (c : EdgeChain (n + 2)), 0 < W n c := fun n c => classWeight_pos h₀ h₁ _ c
  set m : (n : ℕ) → EdgeChain (n + 2) → ℝ :=
    fun n c => cheapestDomainWall (n + 2) p (bondSigns (n + 2) c) with hm
  have hexp : ∀ n c z, W n (c + z) =
      W n c * Real.exp (-domainWallFreeEnergy (n + 2) p (bondSigns (n + 2) c) z) := fun n c z => by
    rw [domainWallFreeEnergy, log_randomBondPartition_sub h₀ h₁, neg_sub, Real.exp_sub,
      Real.exp_log (hpos _ _), Real.exp_log (hpos _ _)]
    exact (mul_div_cancel₀ _ (hpos n c).ne').symm
  -- the cheapest cost bounds the share of the nontrivial classes from both sides
  have hbd : ∀ n c, g n c ≤ 3 * Real.exp (-m n c) ∧
      Real.exp (-m n c) / (1 + 3 * Real.exp (-m n c)) ≤ g n c ∧ 0 ≤ g n c ∧ g n c ≤ 1 := by
    intro n c
    set a := Real.exp (-domainWallFreeEnergy (n + 2) p (bondSigns (n + 2) c)
      (horizontalCycle (n + 2))) with ha
    set b := Real.exp (-domainWallFreeEnergy (n + 2) p (bondSigns (n + 2) c)
      (verticalCycle (n + 2))) with hb
    set d := Real.exp (-domainWallFreeEnergy (n + 2) p (bondSigns (n + 2) c)
      (horizontalCycle (n + 2) + verticalCycle (n + 2))) with hd
    have hgc : g n c = (a + b + d) / (1 + a + b + d) := by
      simp only [hg]
      rw [hexp n c (horizontalCycle (n + 2)), hexp n c (verticalCycle (n + 2)),
        hexp n c (horizontalCycle (n + 2) + verticalCycle (n + 2)), ← ha, ← hb, ← hd]
      field_simp [(hpos n c).ne']
    have hmax : Real.exp (-m n c) = max a (max b d) := by
      rw [ha, hb, hd, ← Real.exp_monotone.map_max, ← Real.exp_monotone.map_max, max_neg_neg,
        max_neg_neg]
      rfl
    have ha0 : 0 < a := Real.exp_pos _
    have hb0 : 0 < b := Real.exp_pos _
    have hd0 : 0 < d := Real.exp_pos _
    have h1 := le_max_left a (max b d)
    have h2 := (le_max_left b d).trans (le_max_right a (max b d))
    have h3 := (le_max_right b d).trans (le_max_right a (max b d))
    have hden : 0 < 1 + a + b + d := by linarith
    have hle : max a (max b d) ≤ a + b + d :=
      max_le (by linarith) (max_le (by linarith) (by linarith))
    rw [hgc, hmax]
    refine ⟨?_, ?_, by positivity, (div_le_one hden).2 (by linarith)⟩
    · exact (div_le_iff₀ hden).2 (by nlinarith)
    · rw [div_le_div_iff₀ (by linarith) hden]
      nlinarith
  have hnn : ∀ n c, 0 ≤ bernoulliWeight p c * g n c := fun n c =>
    mul_nonneg (bernoulliWeight_pos h₀ h₁ _).le (hbd n c).2.2.1
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M := -Real.log (ε / 6) with hM
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (h.2 ⟨h₀, h₁⟩ M).2) (ε / 2) (by linarith)
    refine ⟨N, fun n hn => ?_⟩
    have hs := hN n hn
    rw [Real.dist_eq, abs_lt] at hs
    rw [Real.dist_eq, sub_zero]
    change |∑ c, bernoulliWeight p c * g n c| < ε
    rw [abs_of_nonneg (Finset.sum_nonneg fun c _ => hnn n c)]
    have hle : ∀ c : EdgeChain (n + 2), bernoulliWeight p c * g n c ≤
        bernoulliWeight p c * (ε / 2) + (bernoulliWeight p c -
          if M < m n c then bernoulliWeight p c else 0) := fun c => by
      have hp := (bernoulliWeight_pos h₀ h₁ c).le
      split_ifs with hc
      · rw [sub_self, add_zero]
        refine mul_le_mul_of_nonneg_left ((hbd n c).1.trans ?_) hp
        have : Real.exp (-m n c) ≤ ε / 6 := by
          rw [← Real.exp_log (by linarith : (0 : ℝ) < ε / 6)]
          exact Real.exp_le_exp.2 (by linarith)
        linarith
      · rw [sub_zero]
        nlinarith [(hbd n c).2.2.2]
    refine (Finset.sum_le_sum fun c _ => hle c).trans_lt ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_bernoulliWeight,
      ← Finset.sum_filter]
    linarith
  · refine fun h => (isDomainWallOrdered_iff_inProbability h₀ h₁).2 fun M => ?_
    set δ := Real.exp (-M) / (1 + 3 * Real.exp (-M)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hlow : ∀ n, (1 - ∑ c : EdgeChain (n + 2)
        with M < m n c, bernoulliWeight p c) * δ ≤ ∑ c, bernoulliWeight p c * g n c := fun n => by
      rw [← sum_bernoulliWeight (ι := ZMod (n + 2) × ZMod (n + 2) × Fin 2) p, Finset.sum_filter,
        ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      have hp := (bernoulliWeight_pos h₀ h₁ c).le
      split_ifs with hc
      · rw [sub_self, zero_mul]
        exact hnn n c
      · rw [sub_zero]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hbd n c).2.1) hp
        have := Real.exp_le_exp.2 (neg_le_neg (not_lt.1 hc))
        rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.exp_pos (-M), Real.exp_pos (-m n c)]
    have hup : ∀ n, ∑ c : EdgeChain (n + 2) with M < m n c, bernoulliWeight p c ≤ 1 := fun n =>
      (Finset.sum_le_univ_sum_of_nonneg fun c => (bernoulliWeight_pos h₀ h₁ c).le).trans_eq
        (sum_bernoulliWeight _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n =>
      1 - (∑ c : EdgeChain (n + 2), bernoulliWeight p c * g n c) / δ) ?_ tendsto_const_nhds
      (fun n => ?_) hup
    · simpa using (h.div_const δ).const_sub 1
    · have := (le_div_iff₀ hδ0).2 (hlow n)
      simp only
      linarith

/-- Link: a pair fails exactly when, with the two kinds of errors exchanged as the star operators
see phase flips, what remains is a logical error of the toric code. -/
theorem isLogicalError_iff_fails {DX DZ : (ZMod L × ZMod L → ZMod 2) → EdgeChain L}
    (h : IsPerfectSyndromeDecoder L DX DZ) (a b : EdgeChain L) :
    IsLogicalError L (b + DZ ((squareTorus L).dual.boundary b),
        a + DX ((squareTorus L).boundary a)) ↔
      ¬(a + DX ((squareTorus L).boundary a) ∈ (squareTorus L).boundaries ∧
        b + DZ ((squareTorus L).dual.boundary b) ∈ (squareTorus L).dual.boundaries) := by
  rw [NoisyMemorySanity.isLogicalError_iff, map_add, map_add, h.1, h.2, ZModModule.add_self,
    ZModModule.add_self, and_comm (a := b + _ ∈ _)]
  simp

/-! ### Near `p = 1/2` -/

/-- Property: for `1/4 ≤ p ≤ 1/2` every decoder of boundaries fails with probability at least
`1/4`. The errors are those of a torus of which each edge is erased with probability `1/2`, and
either the erased edges carry a nontrivial cycle or the others a nontrivial cocycle. -/
theorem successX_le {p : ℝ} (h₀ : 1 / 4 ≤ p) (h₁ : p ≤ 1 / 2)
    (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L) :
    successX p D ≤ 3 / 4 := by
  set r := 2 * p - 1 / 2 with hr
  let h (K : Finset (ZMod L × ZMod L × Fin 2)) (e : ZMod L × ZMod L × Fin 2) (a : ZMod 2) : ℝ :=
    if e ∈ K then (if a = 0 then (1 - r) / 2 else r / 2) else 1 / 4
  let W (K : Finset (ZMod L × ZMod L × Fin 2)) (c : EdgeChain L) : ℝ := ∏ e, h K e (c e)
  set N := Fintype.card (ZMod L × ZMod L × Fin 2)
  have hW : ∀ c, bernoulliWeight p c = ∑ K, W K c := fun c => by
    have h1 : bernoulliWeight p c =
        ∏ e, ((if c e = 0 then (1 - r) / 2 else r / 2) + 1 / 4) :=
      Finset.prod_congr rfl fun e _ => (by split_ifs <;> linarith)
    rw [h1, Fintype.prod_add]
    refine Finset.sum_congr rfl fun K _ => ?_
    simp only [W]
    rw [← Finset.prod_mul_prod_compl K fun e => h K e (c e)]
    congr 1 <;> refine Finset.prod_congr rfl fun e he => ?_
    · simp [h, he]
    · simp [h, Finset.mem_compl.1 he]
  have htot : ∀ K, ∑ c, W K c = (1 / 2 : ℝ) ^ N := fun K => by
    simp only [W]
    rw [← Fintype.prod_sum]
    have hsum : ∀ e, ∑ a : ZMod 2, h K e a = 1 / 2 := fun e => by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, Finset.sum_pair zero_ne_one]
      by_cases he : e ∈ K <;> simp [h, he] <;> ring
    simp only [hsum, Finset.prod_const, Finset.card_univ, N]
  have hWnn : ∀ K c, 0 ≤ W K c := fun K c => Finset.prod_nonneg fun e _ => by
    simp only [h]
    split_ifs <;> linarith
  set good : Finset (EdgeChain L) := Finset.univ.filter fun c =>
    c + D ((squareTorus L).boundary c) ∈ (squareTorus L).boundaries with hgood
  set bad : Finset (Finset (ZMod L × ZMod L × Fin 2)) := Finset.univ.filter fun K =>
    ∀ z : EdgeChain L, (squareTorus L).boundary z = 0 → (∀ e ∈ K, z e = 0) →
      z ∈ (squareTorus L).boundaries
    with hbaddef
  have hK : ∀ K, 2 * ∑ c ∈ good, W K c ≤
      (1 / 2 : ℝ) ^ N + if K ∈ bad then (1 / 2 : ℝ) ^ N else 0 := by
    intro K
    have hle : ∑ c ∈ good, W K c ≤ (1 / 2 : ℝ) ^ N :=
      (Finset.sum_le_univ_sum_of_nonneg (hWnn K)).trans_eq (htot K)
    split_ifs with hb
    · linarith
    simp only [hbaddef, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hb
    obtain ⟨z, hz, hz', hwz⟩ := hb
    have hsh : ∀ c, W K (c + z) = W K c := fun c => Finset.prod_congr rfl fun e _ => by
      simp only [h, Pi.add_apply]
      split_ifs with h1 <;> first | rfl | (rw [hz' e h1, add_zero] at *; simp_all)
    have hdisj : Disjoint good (good.image (· + z)) := Finset.disjoint_left.2 fun c hc hc' => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc'
      have h2 := (Finset.mem_filter.1 hc).2
      rw [map_add, hz, add_zero, add_right_comm] at h2
      exact hwz ((Submodule.add_mem_iff_right _ (Finset.mem_filter.1 ha).2).1 h2)
    have hu := (Finset.sum_le_univ_sum_of_nonneg (hWnn K)
      (s := good ∪ good.image (· + z))).trans_eq (htot K)
    rw [Finset.sum_union hdisj, Finset.sum_image fun a _ b _ h => add_right_cancel h] at hu
    simp only [hsh] at hu
    linarith
  have hsucc : successX p D = ∑ K, ∑ c ∈ good, W K c := by
    rw [successX, Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => hW c
  have hbad : 2 * bad.card ≤ 2 ^ N := by
    let σ : ZMod L × ZMod L × Fin 2 → ZMod L × ZMod L × Fin 2 :=
      fun e => (-e.1, -e.2.1, e.2.2.rev)
    let τ : Finset (ZMod L × ZMod L × Fin 2) → Finset (ZMod L × ZMod L × Fin 2) :=
      fun K => (K.image σ)ᶜ
    have hτ : Function.Injective τ := compl_injective.comp
      (Finset.image_injective (Function.Involutive.injective fun e => by simp [σ]))
    have hsub : bad.image τ ⊆ badᶜ := fun K' hK' => by
      obtain ⟨K, hKb, rfl⟩ := Finset.mem_image.1 hK'
      have hKall := (Finset.mem_filter.1 hKb).2
      obtain ⟨y, hy, hnot, hsupp⟩ := exists_cycle_of_forall fun z hz hz' =>
        ((mem_boundaries_iff z).1 (hKall z hz hz')).2.1
      refine Finset.mem_compl.2 fun hb => hnot ((Finset.mem_filter.1 hb).2 y hy fun e he => ?_)
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y e) with h0 | h0
      · exact h0
      · exact absurd (hsupp (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩))
          (Finset.mem_compl.1 he)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hτ, Finset.card_compl, Fintype.card_finset] at hc
    simp only [N] at *
    have := Nat.one_le_two_pow (n := Fintype.card (ZMod L × ZMod L × Fin 2))
    omega
  have h2 := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hK K
  rw [← Finset.mul_sum, ← hsucc, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul,
    nsmul_eq_mul] at h2
  have hone : ((2 ^ N : ℕ) : ℝ) * (1 / 2) ^ N = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  have hcast : (2 : ℝ) * bad.card ≤ ((2 ^ N : ℕ) : ℝ) := by exact_mod_cast hbad
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hcast hpos]

/-- Non-example: for `1/4 ≤ p ≤ 1/2` the model is not ordered and optimal decoding fails with
probability bounded away from zero. -/
theorem not_ordered_of_ge {p : ℝ} (h₀ : 1 / 4 ≤ p) (h₁ : p ≤ 1 / 2) :
    ¬IsDomainWallOrdered p ∧
      ¬Filter.Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) Filter.atTop
        (nhds 0) := by
  constructor
  · intro h
    have hle : ∀ n : ℕ, ∑ c : EdgeChain (n + 2)
        with 0 < cheapestDomainWall (n + 2) p (bondSigns (n + 2) c), bernoulliWeight p c ≤
          3 / 4 := fun n => by
      obtain ⟨D, hD, hmax⟩ := exists_isMaxOn_classWeight p (squareTorus (n + 2)).boundaries
        (squareTorus (n + 2)).boundary
      exact (sum_pos_cheapestDomainWall_le (by linarith) (by linarith) hD hmax).trans
        (successX_le (L := n + 2) h₀ h₁ D)
    have := le_of_tendsto' (h.2 ⟨by linarith, by linarith⟩ 0).2 hle
    norm_num at this
  · intro h
    have hge : ∀ n : ℕ, 1 / 4 ≤ optimalFailureProbability (n + 2) p := fun n => by
      obtain ⟨DX, DZ, -, hopt⟩ := (isLeast_optimalFailureProbability (L := n + 2) p).1
      rw [← hopt, perfectSyndromeFailureProbability_eq]
      have h2 : successX p (crossDecoder DZ) ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun c =>
          bernoulliWeight_nonneg (by linarith) (by linarith) c).trans_eq (sum_bernoulliWeight p)
      have h3 : 0 ≤ successX p DX :=
        Finset.sum_nonneg fun c _ => bernoulliWeight_nonneg (by linarith) (by linarith) c
      have h4 := successX_le (L := n + 2) h₀ h₁ DX
      nlinarith [mul_le_mul_of_nonneg_left h2 h3]
    have := ge_of_tendsto' h hge
    norm_num at this

/-- Non-example: the model is not ordered at `p = 1/2`. -/
theorem not_isNishimoriOrdered_half : ¬IsDomainWallOrdered (1 / 2) :=
  (not_ordered_of_ge (by norm_num) le_rfl).1

/-! ### The two critical probabilities -/

/-- Value: the critical point on the Nishimori line lies between `1/256` and `1/2`. -/
theorem nishimoriCriticalPoint_mem :
    nishimoriCriticalPoint ∈ Set.Icc (1 / 256) (1 / 2) := by
  refine ⟨le_csSup ⟨1 / 2, fun q hq => hq.1.2.le⟩
    ⟨⟨by norm_num, by norm_num⟩, isNishimoriOrdered_of_le (by norm_num) le_rfl⟩, ?_⟩
  exact csSup_le ⟨1 / 256, ⟨by norm_num, by norm_num⟩,
    isNishimoriOrdered_of_le (by norm_num) le_rfl⟩ fun q hq => hq.1.2.le

/-- Value: the critical point stays strictly below `1/2`, at most at `1/4`. -/
theorem nishimoriCriticalPoint_le : nishimoriCriticalPoint ≤ 1 / 4 :=
  csSup_le ⟨1 / 256, ⟨by norm_num, by norm_num⟩,
    isNishimoriOrdered_of_le (by norm_num) le_rfl⟩ fun q hq =>
      (lt_or_ge q (1 / 4)).elim le_of_lt fun h =>
        absurd hq.2 (not_ordered_of_ge h hq.1.2.le).1

/-- Value: the optimal threshold lies between `1/256` and `1/4`. -/
theorem optimalThreshold_mem : optimalThreshold ∈ Set.Icc (1 / 256) (1 / 4) := by
  refine ⟨le_csSup ⟨1 / 2, fun q hq => hq.1.2.le⟩ ⟨⟨by norm_num, by norm_num⟩,
    tendsto_optimalFailureProbability (by norm_num) le_rfl⟩, ?_⟩
  exact csSup_le ⟨1 / 256, ⟨by norm_num, by norm_num⟩,
    tendsto_optimalFailureProbability (by norm_num) le_rfl⟩ fun q hq =>
      (lt_or_ge q (1 / 4)).elim le_of_lt fun h =>
        absurd hq.2 (not_ordered_of_ge h hq.1.2.le).2

/-- Link: for `0 < p < 1` the model is ordered exactly when optimal decoding succeeds in the limit,
and so the critical point is the optimal threshold. -/
theorem nishimoriCriticalPoint_eq_optimalThreshold :
    (∀ p : ℝ, 0 < p → p < 1 → (IsDomainWallOrdered p ↔
      Filter.Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) Filter.atTop (nhds 0))) ∧
    nishimoriCriticalPoint = optimalThreshold := by
  have key : ∀ p : ℝ, 0 < p → p < 1 → (IsDomainWallOrdered p ↔
      Filter.Tendsto (fun n : ℕ => optimalFailureProbability (n + 2) p) Filter.atTop (nhds 0)) := by
    intro p h₀ h₁
    have hone : ∀ {L : ℕ} [NeZero L] (D : (ZMod L × ZMod L → ZMod 2) → EdgeChain L),
        0 ≤ successX p D ∧ successX p D ≤ 1 := fun D =>
      ⟨Finset.sum_nonneg fun c _ => bernoulliWeight_nonneg h₀.le h₁.le c,
        (Finset.sum_le_univ_sum_of_nonneg fun c =>
          bernoulliWeight_nonneg h₀.le h₁.le c).trans_eq (sum_bernoulliWeight p)⟩
    constructor
    · intro h
      have hle : ∀ n : ℕ, optimalFailureProbability (n + 2) p ≤ 2 * (1 - ∑ c : EdgeChain (n + 2)
          with 0 < cheapestDomainWall (n + 2) p (bondSigns (n + 2) c), bernoulliWeight p c) :=
        fun n => by
        obtain ⟨D, hD, hmax⟩ := exists_isMaxOn_classWeight p (squareTorus (n + 2)).boundaries
          (squareTorus (n + 2)).boundary
        refine ((isLeast_optimalFailureProbability p).2
          ⟨D, crossDecoder D, ⟨hD, dual_boundary_crossDecoder hD⟩, rfl⟩).trans ?_
        rw [perfectSyndromeFailureProbability_eq, crossDecoder_crossDecoder]
        have := sum_pos_cheapestDomainWall_le h₀ h₁ hD hmax
        nlinarith [mul_self_nonneg (1 - successX p D)]
      refine squeeze_zero (fun n => ?_) hle
        (by simpa using ((h.2 ⟨h₀, h₁⟩ 0).2.const_sub 1).const_mul 2)
      obtain ⟨DX, DZ, -, hr⟩ := (isLeast_optimalFailureProbability (L := n + 2) p).1
      exact hr ▸ (perfectSyndromeFailureProbability_mem h₀.le h₁.le DX DZ).1
    · refine fun h => (isDomainWallOrdered_iff_inProbability h₀ h₁).2 fun M => ?_
      have hlim : Filter.Tendsto (fun n : ℕ =>
          1 - 3 * ((1 + Real.exp M) * optimalFailureProbability (n + 2) p))
          Filter.atTop (nhds 1) := by
        simpa using ((h.const_mul (1 + Real.exp M)).const_mul 3).const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun n => ?_)
        fun n => (Finset.sum_le_univ_sum_of_nonneg fun c =>
          bernoulliWeight_nonneg h₀.le h₁.le c).trans_eq (sum_bernoulliWeight p)
      obtain ⟨DX, DZ, -, hr⟩ := (isLeast_optimalFailureProbability (L := n + 2) p).1
      have hDX : 1 - successX p DX ≤ optimalFailureProbability (n + 2) p := by
        rw [← hr, perfectSyndromeFailureProbability_eq]
        nlinarith [hone DX, hone (crossDecoder DZ)]
      have hb := (sum_not_gt_cheapestDomainWall_le h₀ h₁ M DX).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDX
          (add_pos zero_lt_one (Real.exp_pos M)).le) (by norm_num))
      have hsplit : ∑ c : EdgeChain (n + 2) with M < cheapestDomainWall (n + 2) p
          (bondSigns (n + 2) c), bernoulliWeight p c + ∑ c : EdgeChain (n + 2) with
            ¬M < cheapestDomainWall (n + 2) p (bondSigns (n + 2) c), bernoulliWeight p c = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not, sum_bernoulliWeight]
      linarith
  refine ⟨key, congrArg sSup (Set.ext fun p => and_congr_right fun hp => ?_)⟩
  exact key p hp.1 (hp.2.trans (by norm_num))

/-- Property: where the model is ordered the average cost of every domain wall diverges. -/
theorem tendsto_averageWallCost {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (h : IsDomainWallOrdered p)
    {k : ZMod 2 × ZMod 2} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => averageWallCost (n + 2) p (straightCycle k)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
    ((isLeast_cheapestDomainWall (L := n + 2) p (bondSigns (n + 2) c)).2 ?_)
    (bernoulliWeight_pos h₀ h₁ c).le) (tendsto_average_of_ordered h₀ h₁ h)
  exact ⟨_, (straightCycle_spec k).1, straightCycle_notMem hk, rfl⟩

/-- Link: the critical point is that of the order parameter of the source, the supremum of the
probabilities at which the average cost of every domain wall around the torus diverges. -/
theorem nishimoriCriticalPoint_eq_averageWallCost :
    nishimoriCriticalPoint = sSup {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | ∀ k : ZMod 2 × ZMod 2, k ≠ 0 →
      Tendsto (fun n : ℕ => averageWallCost (n + 2) p (straightCycle k)) atTop atTop} := by
  have hne : {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | IsDomainWallOrdered p}.Nonempty :=
    ⟨1 / 256, by norm_num, isNishimoriOrdered_of_le (by norm_num) le_rfl⟩
  have hsub : {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | IsDomainWallOrdered p} ⊆
      {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | ∀ k : ZMod 2 × ZMod 2, k ≠ 0 → Tendsto (fun n : ℕ =>
        averageWallCost (n + 2) p (straightCycle k)) atTop atTop} := fun p hp =>
    ⟨hp.1, fun k hk => tendsto_averageWallCost hp.1.1 (hp.1.2.trans (by norm_num)) hp.2 hk⟩
  refine le_antisymm (csSup_le_csSup ⟨1 / 2, fun p hp => hp.1.2.le⟩ hne hsub)
    (csSup_le (hne.mono hsub) fun q hq => le_of_forall_lt_imp_le_of_dense fun p hpq => ?_)
  rcases le_or_gt p 0 with hp | hp
  · exact hp.trans (by linarith [nishimoriCriticalPoint_mem.1])
  · exact le_csSup ⟨1 / 2, fun p hp => hp.1.2.le⟩ ⟨⟨hp, hpq.trans hq.1.2⟩,
      isNishimoriOrdered_of_averageWallCost hp hpq hq.1.2 hq.2⟩

/-- Link: the optimal threshold is the critical point of the average cost of the domain walls. -/
theorem optimalThreshold_eq_averageWallCost :
    optimalThreshold = sSup {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | ∀ k : ZMod 2 × ZMod 2, k ≠ 0 →
      Tendsto (fun n : ℕ => averageWallCost (n + 2) p (straightCycle k)) atTop atTop} :=
  nishimoriCriticalPoint_eq_optimalThreshold.2.symm.trans nishimoriCriticalPoint_eq_averageWallCost

/-- Link: away from the critical point the model is ordered exactly where the average cost of every
domain wall around the torus diverges. -/
theorem isNishimoriOrdered_iff_averageWallCost {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) :
    IsDomainWallOrdered p ↔ ∀ k : ZMod 2 × ZMod 2, k ≠ 0 →
      Tendsto (fun n : ℕ => averageWallCost (n + 2) p (straightCycle k)) atTop atTop := by
  refine ⟨fun h k hk => tendsto_averageWallCost hp.1 (hp.2.trans (by norm_num)) h hk, fun h => ?_⟩
  rw [nishimoriCriticalPoint_eq_averageWallCost] at hne
  have hlt := hne.lt_of_le (le_csSup ⟨1 / 2, fun q hq => hq.1.2.le⟩ ⟨hp, h⟩)
  obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup (by exact ⟨p, hp, h⟩) hlt
  exact isNishimoriOrdered_of_averageWallCost hp.1 hpq hq.1.2 hq.2

/-- Link: where the model is ordered its spins are ferromagnetically ordered, for every
`0 < p < 1`. If the spins of two rows of the torus are held parallel within each row, then the two
rows are parallel to each other, wherever they are: the partition function with opposite rows is
negligible against that with parallel rows, and the mean correlation of the rows tends to one. -/
theorem fixedRows_parallel {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (h : IsDomainWallOrdered p)
    (k : (n : ℕ) → ZMod (n + 2)) :
    (∀ ε > 0, Tendsto (fun n : ℕ => ∑ c : EdgeChain (n + 2)
        with ε * FurtherNotions.ToricCode.fixedRowsPartition (n + 2) (nishimoriCoupling p)
            (bondSigns (n + 2) c) (k n) 1 ≤
          FurtherNotions.ToricCode.fixedRowsPartition (n + 2) (nishimoriCoupling p)
            (bondSigns (n + 2) c) (k n) (-1), bernoulliWeight p c) atTop (𝓝 0)) ∧
      Tendsto (fun n : ℕ => FurtherNotions.ToricCode.meanRowCorrelation (n + 2) p (k n)) atTop (𝓝 1) :=
  ⟨fun _ hε => FurtherNotions.ToricCode.tendsto_fixedRowsPartition h₀ h₁ h hε k,
    FurtherNotions.ToricCode.tendsto_meanRowCorrelation h₀ h₁ h k⟩

/-- Link: for `3 / 14 ≤ p ≤ 1 / 2` the spins are disordered. The mean correlation of two rows of
parallel spins at opposite places of the torus tends to zero, so the model is not ordered. -/
theorem fixedRows_uncorrelated {p : ℝ} (h₀ : 3 / 14 ≤ p) (h₁ : p ≤ 1 / 2) :
    Tendsto (fun n : ℕ => FurtherNotions.ToricCode.meanRowCorrelation (n + 2) p ((n + 2) / 2 : ℕ)) atTop
      (𝓝 0) ∧ ¬ IsDomainWallOrdered p :=
  ⟨FurtherNotions.ToricCode.tendsto_meanRowCorrelation_half h₀ h₁,
    FurtherNotions.ToricCode.not_isNishimoriOrdered h₀ h₁⟩

/-- The mean squared magnetisation is a mean of squares. -/
theorem meanSquaredMagnetisation_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    0 ≤ FurtherNotions.ToricCode.meanSquaredMagnetisation L p := by
  refine div_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (bernoulliWeight_nonneg h₀ h₁ c) ?_)
    (by positivity)
  simp only [FurtherNotions.ToricCode.spinCorrelation, ← Finset.sum_div]
  refine div_nonneg ?_ (randomBondPartition_pos _ _).le
  rw [Finset.sum_congr rfl fun f _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_nonneg fun σ _ => ?_
  simp only [← Finset.sum_mul, Units.val_mul, Int.cast_mul]
  rw [← Finset.sum_mul_sum]
  exact mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le

/-- Link: for `p ≤ 1/256` the model is ordered and has a spontaneous magnetisation; for
`1/4 ≤ p ≤ 1/2` it is not ordered and has none. -/
theorem magnetisation :
    (∀ p : ℝ, 0 < p → p ≤ 1 / 256 → IsDomainWallOrdered p ∧
      ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ FurtherNotions.ToricCode.meanSquaredMagnetisation (n + 2) p) ∧
    ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 1 / 2 → ¬IsDomainWallOrdered p ∧
      Tendsto (fun n : ℕ => FurtherNotions.ToricCode.meanSquaredMagnetisation (n + 2) p)
        atTop (𝓝 0) := by
  refine ⟨fun p h₀ h₁ => ⟨isNishimoriOrdered_of_le h₀ h₁,
    FurtherNotions.ToricCode.eventually_le_meanSquaredMagnetisation h₀ h₁⟩, fun p h₀ h₁ =>
      ⟨(not_ordered_of_ge h₀ h₁).1, squeeze_zero
        (fun n => meanSquaredMagnetisation_nonneg (by linarith) (by linarith))
        (fun n => FurtherNotions.ToricCode.meanSquaredMagnetisation_le h₀ h₁)
        (tendsto_const_nhds.div_atTop ?_)⟩⟩
  exact (tendsto_pow_atTop two_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

/-- Link: the source defines order by the spins. The critical point of the magnetisation, up to
which its mean square does not tend to zero, is that of the domain walls. -/
theorem ferromagneticCriticalPoint_eq :
    ComparisonTheorems.RandomBond.ferromagneticCriticalPoint = nishimoriCriticalPoint :=
  AdditionalLemmas.RandomBond.ferromagneticCriticalPoint_eq

/-- Link: for `0 < p < 1 / 2` away from the critical point, the domain walls order the model exactly
where the spins do, in the sense that the mean squared magnetisation does not tend to zero. -/
theorem isDomainWallOrdered_iff_magnetised {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) :
    IsDomainWallOrdered p ↔
      ComparisonTheorems.RandomBond.IsFerromagneticallyOrdered (nishimoriCoupling p) p := by
  have h : p ≤ nishimoriCriticalPoint → IsDomainWallOrdered p ∧
      ComparisonTheorems.RandomBond.IsFerromagneticallyOrdered (nishimoriCoupling p) p := fun hle => by
    obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup
      (by exact ⟨1 / 256, by norm_num, isNishimoriOrdered_of_le (by norm_num) le_rfl⟩)
      (hle.lt_of_ne hne)
    exact AdditionalLemmas.RandomBond.order_of_order hq.1.2 ⟨hp.1, hpq⟩ (.inl hq.2)
  exact ⟨fun hp' => (h (le_csSup ⟨1 / 2, fun q hq => hq.1.2.le⟩ ⟨hp, hp'⟩)).2, fun hp' =>
    (h (ferromagneticCriticalPoint_eq ▸ le_csSup ⟨1 / 2, fun q hq => hq.1.2.le⟩ ⟨hp, hp'⟩)).1⟩

/-- Property: exchanging `p` and `1 - p` while reversing all bonds keeps the free energy. -/
theorem cheapestDomainWall_one_sub (p : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    cheapestDomainWall L (1 - p) (-τ) = cheapestDomainWall L p τ := by
  have hβ : nishimoriCoupling (1 - p) = -nishimoriCoupling p := by
    rw [nishimoriCoupling, nishimoriCoupling, sub_sub_cancel, ← neg_div, ← Real.log_inv, inv_div]
  have hZ : ∀ β σ, randomBondPartition L (-β) (-σ) = randomBondPartition L β σ := fun β σ => by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    simp [neg_mul]
  simp only [cheapestDomainWall, domainWallFreeEnergy, hβ, neg_mul, hZ]

/-- Property: the model is ordered at `1 - p` exactly when it is at `p`. -/
theorem isNishimoriOrdered_one_sub (p : ℝ) :
    IsDomainWallOrdered (1 - p) ↔ IsDomainWallOrdered p := by
  classical
  have hsum : ∀ (n : ℕ) (f : ℝ → ℝ), ∑ c : EdgeChain (n + 2), bernoulliWeight (1 - p) c *
      f (cheapestDomainWall (n + 2) (1 - p) (bondSigns (n + 2) c)) = ∑ c : EdgeChain (n + 2),
        bernoulliWeight p c * f (cheapestDomainWall (n + 2) p (bondSigns (n + 2) c)) := by
    intro n f
    refine Fintype.sum_equiv (Equiv.addRight (1 : EdgeChain (n + 2))) _ _ fun c => ?_
    have hb : bernoulliWeight p (c + 1) = bernoulliWeight (1 - p) c :=
      Finset.prod_congr rfl fun i _ => by
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c i) with h | h <;>
          simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
    rw [Equiv.coe_addRight, bondSigns_add, bondSigns_zero_one.2, mul_neg, mul_one, hb,
      ← cheapestDomainWall_one_sub p (-bondSigns (n + 2) c), neg_neg]
  refine and_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    (imp_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ (forall_congr' fun M => ?_))
  have h := fun n => hsum n fun x => if M < x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
  simp only [h, hsum _ fun x => x]

/-- Property: the average cost of a domain wall is the same at `p` and at `1 - p`. -/
theorem averageWallCost_one_sub (p : ℝ) (z : EdgeChain L) :
    averageWallCost L (1 - p) z = averageWallCost L p z := by
  have hβ : nishimoriCoupling (1 - p) = -nishimoriCoupling p := by
    rw [nishimoriCoupling, nishimoriCoupling, sub_sub_cancel, ← neg_div, ← Real.log_inv, inv_div]
  have hZ : ∀ β σ, randomBondPartition L (-β) σ = randomBondPartition L β (-σ) := fun β σ => by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    simp [neg_mul]
  refine Fintype.sum_equiv (Equiv.addRight (1 : EdgeChain L)) _ _ fun c => ?_
  have hb : bernoulliWeight p (c + 1) = bernoulliWeight (1 - p) c :=
    Finset.prod_congr rfl fun i _ => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c i) with h | h <;>
        simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
  rw [Equiv.coe_addRight, hb, domainWallFreeEnergy, domainWallFreeEnergy, hβ, hZ, hZ, bondSigns_add,
    bondSigns_zero_one.2, mul_neg, mul_one, neg_mul]

/-- Link: away from the critical point and its mirror image the model is ordered exactly where the
average cost of every domain wall around the torus diverges. -/
theorem isDomainWallOrdered_iff_averageWallCost {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    (hne : p ≠ nishimoriCriticalPoint) (hne' : 1 - p ≠ nishimoriCriticalPoint) :
    IsDomainWallOrdered p ↔ ∀ k : ZMod 2 × ZMod 2, k ≠ 0 →
      Tendsto (fun n : ℕ => averageWallCost (n + 2) p (straightCycle k)) atTop atTop := by
  rcases lt_trichotomy p (1 / 2) with hp | rfl | hp
  · exact isNishimoriOrdered_iff_averageWallCost ⟨h₀, hp⟩ hne
  · refine ⟨fun h => absurd h not_isNishimoriOrdered_half, fun h => ?_⟩
    have h' := h (1, 0) (by decide)
    simp only [averageWallCost, domainWallFreeEnergy, nishimoriCoupling_half.1,
      randomBondPartition_zero, sub_self, mul_zero, Finset.sum_const_zero] at h'
    exact absurd h' (not_tendsto_const_atTop _ _)
  · rw [← isNishimoriOrdered_one_sub,
      isNishimoriOrdered_iff_averageWallCost ⟨by linarith, by linarith⟩ hne']
    simp only [averageWallCost_one_sub]

set_option linter.deprecated false in
/-- The notion says the same. -/
theorem isNishimoriOrdered_iff (p : ℝ) : IsNishimoriOrdered p ↔ IsDomainWallOrdered p := Iff.rfl

set_option linter.deprecated false in
/-- Value: the model is ordered for few negative bonds and at the end `1`
of the line, and disordered at `1 / 2`. -/
theorem isNishimoriOrdered_examples :
    (∀ p : ℝ, 0 < p → p ≤ 1 / 256 → IsNishimoriOrdered p) ∧
      IsNishimoriOrdered 1 ∧ ¬IsNishimoriOrdered (1 / 2) :=
  ⟨fun _ => isNishimoriOrdered_of_le, isNishimoriOrdered_ends.2.1, not_isNishimoriOrdered_half⟩

set_option linter.deprecated false in
/-- Link: the source (p. 24) tells the two phases apart by the spins. For `0 < p < 1 / 2` away from
the critical point, the mean squared magnetisation, the mean correlation of two spins averaged over
all pairs of spins, tends to a nonzero constant exactly where the model is ordered, and to zero
exactly where it is not. -/
theorem isNishimoriOrdered_iff_magnetised {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) :
    (IsNishimoriOrdered p ↔ ∃ μ ≠ 0, Tendsto (fun n : ℕ =>
      ComparisonTheorems.RandomBond.meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p)
        atTop (𝓝 μ)) ∧
      (¬IsNishimoriOrdered p ↔ Tendsto (fun n : ℕ =>
        ComparisonTheorems.RandomBond.meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p)
          atTop (𝓝 0)) := by
  have h := isDomainWallOrdered_iff_magnetised hp hne
  refine ⟨⟨fun ho => ?_, fun ⟨μ, hμ, ht⟩ => h.2 fun h0 => hμ (tendsto_nhds_unique ht h0)⟩,
    not_iff_comm.1 h.symm⟩
  obtain ⟨μ, hμ, ht⟩ := (AdditionalLemmas.RandomBond.isNishimoriOrdered_iff_exists_tendsto hp hne).1 ho
  exact ⟨μ, hμ.ne', ht⟩

set_option linter.deprecated false in
/-- Link: the criterion of the source (p. 19). For `0 < p < 1` the model is ordered exactly when the
conditional probability that a chain with the syndrome of the error `E` differs from `E` by a
nontrivial cycle `D`, averaged over the errors, tends to zero. -/
theorem isNishimoriOrdered_iff_cycles {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) :
    IsNishimoriOrdered p ↔ Tendsto (fun n : ℕ => ∑ E : EdgeChain (n + 2), bernoulliWeight p E *
      ((∑ D : EdgeChain (n + 2) with (squareTorus (n + 2)).boundary D = 0 ∧
            D ∉ (squareTorus (n + 2)).boundaries, bernoulliWeight p (E + D)) /
        ∑ D : EdgeChain (n + 2) with (squareTorus (n + 2)).boundary D = 0,
          bernoulliWeight p (E + D))) atTop (𝓝 0) :=
  isNishimoriOrdered_iff_nontrivialCycles h₀ h₁

set_option linter.deprecated false in
/-- Link: the defining property of the disordered phase in the source (p. 24) is that the spin
correlations decay with the distance. For `0 < p < 1 / 2` away from the critical point, the model is
ordered exactly when they do not: the correlation of two spins, averaged over the bonds, does not
tend to zero as their distance grows. -/
theorem isNishimoriOrdered_iff_not_decay {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hne : p ≠ nishimoriCriticalPoint) : IsNishimoriOrdered p ↔
      ¬∀ ε > 0, ∃ R : ℕ, ∀ (n : ℕ) (f g : ZMod (n + 2) × ZMod (n + 2)),
        R ≤ max (g.1 - f.1).valMinAbs.natAbs (g.2 - f.2).valMinAbs.natAbs →
          |∑ c : EdgeChain (n + 2), bernoulliWeight p c * FurtherNotions.ToricCode.spinCorrelation (n + 2)
            (nishimoriCoupling p) (bondSigns (n + 2) c) f g| < ε :=
  AdditionalLemmas.RandomBond.isDomainWallOrdered_iff_not_correlationsDecay hp hne

end RandomBondSanity

end ToricCode
