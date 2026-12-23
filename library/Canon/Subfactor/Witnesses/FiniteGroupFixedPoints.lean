import Canon.Subfactor.Witnesses.FiniteGroupActions
import Canon.Lemmas.Subfactor.BasicConstructionFactor

/-!
# Fixed points of a finite group of outer automorphisms of a factor of type II₁

For a finite group `Q` of outer automorphisms of a factor `P` of type II₁ the fixed point
algebra is a factor of type II₁ of Jones index `|Q|` in `P`. This file gives such an action for
every finite group `Q`.

Let `G` be the semidirect product of a normal subgroup `K` by `Q`, with `r q` the element of `G`
of `q`, and let `P = ⟨L(G), e⟩` be the basic construction of `L(K) ⊆ L(G)` on `ℓ²(G)`, the
commutant of the right multiplications by the elements of `L(K)`.

* `GroupVonNeumann.rightRegular_eq_rmul`: the right translation by `g` is the right
  multiplication by the left translation by `g⁻¹`.
* `GroupVonNeumann.rightRegular_mul_mul_rightRegular_inv_mem`: conjugation by a right translation
  preserves `P`.
* `GroupVonNeumann.mem_groupVN_top_iff_mem_basicConstruction`: the operators of `P` that commute
  with the right translations by the `r q` are those of `L(G)`.
* `GroupVonNeumann.not_exists_unitary_rightRegular_mul_mul_eq`: conjugation by the right
  translation by an element outside `K` is not an inner automorphism of `P`.
* `GroupVonNeumann.exists_isIIOneFactor_fixedPoints`: for every finite group `Q`, a factor of
  type II₁ with an outer action of `Q` whose fixed points are a factor of type II₁ of index
  `|Q|`; the group is the wreath product of the group of the permutations of `ℕ` by `Q`.

The file only provides examples and lemmas; it defines no notion of the library.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

section RightTranslations

variable {G : Type*} [Group G]

/-- Right translation by the identity is the identity operator. -/
theorem rightRegular_one : rightRegular G 1 = 1 := by
  ext f h
  rw [rightRegular_apply]; simp

/-- Right translation is multiplicative. -/
theorem rightRegular_mul (g h : G) :
    rightRegular G (g * h) = rightRegular G g * rightRegular G h := by
  ext f k
  show rightRegular G (g * h) f k = rightRegular G g (rightRegular G h f) k
  rw [rightRegular_apply, rightRegular_apply, rightRegular_apply]
  simp [mul_assoc]

/-- **Right translations are right multiplications.** In the standard form of `L(G)` on `ℓ²(G)`
the right translation by `g` is the right multiplication by the left translation by `g⁻¹`. -/
theorem rightRegular_eq_rmul (g : G) :
    rightRegular G g =
      TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) (leftRegular G g⁻¹) := by
  have hcyc := isCyclic_groupVN_top (G := G)
  have hbal := (isTracial_groupVN_top (G := G)).isBalanced
  have hm : leftRegular G g⁻¹ ∈ groupVN (⊤ : Subgroup G) :=
    leftRegular_mem_groupVN (Subgroup.mem_top _)
  refine hcyc.eq_of_apply_eq ?_ (TracialVector.rmul_mem_commutant hcyc hbal hm) ?_
  · rw [VonNeumannAlgebra.mem_commutant_iff]
    intro x hx
    exact mul_rightRegular_of_mem_groupVN hx g
  · rw [TracialVector.rmul_self hcyc hbal hm, rightRegular_delta, leftRegular_delta, one_mul,
      mul_one]

/-- The adjoint of the right translation by `g` is the right translation by `g⁻¹`. -/
theorem star_rightRegular (g : G) : star (rightRegular G g) = rightRegular G g⁻¹ := by
  rw [rightRegular_eq_rmul, rightRegular_eq_rmul, inv_inv,
    TracialVector.star_rmul isCyclic_groupVN_top isTracial_groupVN_top
      (leftRegular_mem_groupVN (Subgroup.mem_top _)), star_leftRegular, inv_inv]

/-- **The basic construction of `L(Λ) ⊆ L(G)` on `ℓ²(G)`** is the commutant of the right
multiplications by the elements of `L(Λ)`. -/
theorem mem_basicConstruction_groupVN_iff (Λ : Subgroup G)
    {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ TracialVector.basicConstruction (groupVN Λ) (groupVN (⊤ : Subgroup G)) (delta 1) ↔
      ∀ n ∈ groupVN Λ, x * TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n =
        TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n * x := by
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN Λ ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  exact TracialVector.mem_basicConstruction_iff isCyclic_groupVN_top isTracial_groupVN_top
    (hτ.isExpectation_traceExpectation hNM) fun y hy => hτ.traceExpectation_trace hNM hy

/-- **Right translations normalise the basic construction.** For a normal subgroup `K` of `G`,
conjugation by the right translation by any `g` preserves the basic construction of
`L(K) ⊆ L(G)`. -/
theorem rightRegular_mul_mul_rightRegular_inv_mem (K : Subgroup G) [K.Normal] (g : G)
    {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ TracialVector.basicConstruction (groupVN K) (groupVN (⊤ : Subgroup G))
      (delta 1)) :
    rightRegular G g * x * rightRegular G g⁻¹ ∈
      TracialVector.basicConstruction (groupVN K) (groupVN (⊤ : Subgroup G)) (delta 1) := by
  have hcyc := isCyclic_groupVN_top (G := G)
  have hbal := (isTracial_groupVN_top (G := G)).isBalanced
  have hL : ∀ k : G, leftRegular G k ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have h1 : rightRegular G g * rightRegular G g⁻¹ = 1 := by
    rw [← rightRegular_mul, mul_inv_cancel, rightRegular_one]
  rw [mem_basicConstruction_groupVN_iff] at hx ⊢
  intro n hn
  have hnG : n ∈ groupVN (⊤ : Subgroup G) := groupVN_mono le_top hn
  have hn' : leftRegular G g⁻¹ * n * leftRegular G g ∈ groupVN K := by
    have := leftRegular_mul_mul_leftRegular_inv_mem K g⁻¹ hn
    rwa [inv_inv] at this
  have hc : rightRegular G g⁻¹ * TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n *
      rightRegular G g = TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1)
        (leftRegular G g⁻¹ * n * leftRegular G g) := by
    rw [rightRegular_eq_rmul g⁻¹, rightRegular_eq_rmul g, inv_inv,
      TracialVector.rmul_mul_rmul hcyc hbal (hL g) hnG,
      TracialVector.rmul_mul_rmul hcyc hbal (mul_mem hnG (hL g)) (hL g⁻¹), mul_assoc]
  have hx' := hx _ hn'
  rw [← hc] at hx'
  calc rightRegular G g * x * rightRegular G g⁻¹ *
        TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n
      = rightRegular G g * (x * (rightRegular G g⁻¹ *
          TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n * rightRegular G g)) *
          rightRegular G g⁻¹ := by
        simp only [mul_assoc, h1, mul_one]
    _ = rightRegular G g * (rightRegular G g⁻¹ *
          TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n * rightRegular G g * x) *
          rightRegular G g⁻¹ := by rw [hx']
    _ = TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1) n *
          (rightRegular G g * x * rightRegular G g⁻¹) := by
        simp only [← mul_assoc, h1, one_mul]

end RightTranslations

section FixedPoints

variable {G : Type*} [Group G] {Q : Type*} [Group Q]

/-- **The fixed points of the right translations.** Let `π` be a homomorphism of `G` onto `Q`
with a section `r`. The operators of the basic construction of `L(ker π) ⊆ L(G)` that commute
with the right translations by the elements `r q` are exactly the operators of `L(G)`. -/
theorem mem_groupVN_top_iff_mem_basicConstruction (π : G →* Q) (r : Q → G)
    (hr : ∀ q, π (r q) = q) {x : GroupL2 G →L[ℂ] GroupL2 G} :
    x ∈ groupVN (⊤ : Subgroup G) ↔
      x ∈ TracialVector.basicConstruction (groupVN π.ker) (groupVN (⊤ : Subgroup G))
        (delta 1) ∧ ∀ q, rightRegular G (r q) * x = x * rightRegular G (r q) := by
  constructor
  · intro hx
    exact ⟨TracialVector.le_basicConstruction hx,
      fun q => (mul_rightRegular_of_mem_groupVN hx (r q)).symm⟩
  · rintro ⟨hx, hq⟩
    rw [mem_basicConstruction_groupVN_iff] at hx
    rw [mem_groupVN_top_iff]
    intro g
    have hk : g * (r (π g))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hr, mul_inv_cancel]
    have h1 := hx _ (leftRegular_mem_groupVN (π.ker.inv_mem hk))
    rw [← rightRegular_eq_rmul] at h1
    have h2 : rightRegular G g = rightRegular G (g * (r (π g))⁻¹) * rightRegular G (r (π g)) := by
      rw [← rightRegular_mul, inv_mul_cancel_right]
    rw [h2, ← mul_assoc, h1, mul_assoc, ← hq, mul_assoc]

/-- **The right translations outside the subgroup act by outer automorphisms.** Let `K` be a
normal subgroup of `G` such that every nontrivial element of `G` has infinitely many conjugates
under `K`. For `g` outside `K`, conjugation by the right translation by `g` is not implemented
by a unitary of the basic construction of `L(K) ⊆ L(G)`. -/
theorem not_exists_unitary_rightRegular_mul_mul_eq (K : Subgroup G)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ K, k = h * g * h⁻¹}.Infinite) {g : G} (hg : g ∉ K) :
    ¬ ∃ u ∈ TracialVector.basicConstruction (groupVN K) (groupVN (⊤ : Subgroup G)) (delta 1),
      star u * u = 1 ∧ u * star u = 1 ∧
      ∀ x ∈ TracialVector.basicConstruction (groupVN K) (groupVN (⊤ : Subgroup G)) (delta 1),
        rightRegular G g * x * rightRegular G g⁻¹ = u * x * star u := by
  rintro ⟨u, hu, hu1, hu2, hconj⟩
  have hcyc := isCyclic_groupVN_top (G := G)
  have htr := isTracial_groupVN_top (G := G)
  have hbal := htr.isBalanced
  have hτ := isTrace_groupVN (⊤ : Subgroup G)
  have hNM : groupVN K ≤ groupVN (⊤ : Subgroup G) := groupVN_mono le_top
  have hE := hτ.isExpectation_traceExpectation hNM
  have hL : ∀ k : G, leftRegular G k ∈ groupVN (⊤ : Subgroup G) := fun k =>
    leftRegular_mem_groupVN (Subgroup.mem_top k)
  have h1 : rightRegular G g⁻¹ * rightRegular G g = 1 := by
    rw [← rightRegular_mul, inv_mul_cancel, rightRegular_one]
  have h1' : rightRegular G g * rightRegular G g⁻¹ = 1 := by
    rw [← rightRegular_mul, mul_inv_cancel, rightRegular_one]
  -- `star u * ρ g` commutes with the basic construction, so it is a right multiplication by
  -- an element of `L(K)`
  have hS : star u * rightRegular G g ∈
      TracialVector.rightAction (groupVN K) (groupVN (⊤ : Subgroup G)) (delta 1) := by
    rw [← VonNeumannAlgebra.commutant_commutant
      (TracialVector.rightAction (groupVN K) (groupVN (⊤ : Subgroup G)) (delta 1)),
      VonNeumannAlgebra.mem_commutant_iff]
    intro x hx
    have h2 := hconj x hx
    calc x * (star u * rightRegular G g)
        = star u * (u * x * star u) * rightRegular G g := by
          simp only [← mul_assoc, hu1, one_mul]
      _ = star u * rightRegular G g * x := by
          rw [← h2]
          simp only [mul_assoc, h1, mul_one]
  obtain ⟨n, hn, hSn⟩ := TracialVector.exists_eq_rmul_of_mem_rightAction hcyc htr hE
    (fun y hy => hτ.traceExpectation_trace hNM hy) hS
  have hnG : n ∈ groupVN (⊤ : Subgroup G) := hNM hn
  -- hence `u` is the right multiplication by `m = star n * λ g⁻¹`
  have hum : u = TracialVector.rmul (groupVN (⊤ : Subgroup G)) (delta 1)
      (star n * leftRegular G g⁻¹) := by
    have h3 : u = rightRegular G g * star (star u * rightRegular G g) := by
      rw [star_mul, star_star, star_rightRegular, ← mul_assoc, h1', one_mul]
    rw [h3, hSn, TracialVector.star_rmul hcyc htr hnG, rightRegular_eq_rmul,
      TracialVector.rmul_mul_rmul hcyc hbal (hL g⁻¹) (star_mem hnG)]
  have hmG : star n * leftRegular G g⁻¹ ∈ groupVN (⊤ : Subgroup G) :=
    mul_mem (star_mem hnG) (hL g⁻¹)
  -- `m` commutes with `L(K)`, so it is a scalar
  have hcomm : ∀ h ∈ K, leftRegular G h * (star n * leftRegular G g⁻¹) =
      star n * leftRegular G g⁻¹ * leftRegular G h := by
    intro h hh
    have hhK : leftRegular G h ∈ groupVN K := leftRegular_mem_groupVN hh
    have h4 := (mem_basicConstruction_groupVN_iff K).mp hu _ hhK
    rw [hum, TracialVector.rmul_mul_rmul hcyc hbal hmG (hL h),
      TracialVector.rmul_mul_rmul hcyc hbal (hL h) hmG] at h4
    have h5 := congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1)) h4
    simp only [TracialVector.rmul_self hcyc hbal (mul_mem (hL h) hmG),
      TracialVector.rmul_self hcyc hbal (mul_mem hmG (hL h))] at h5
    have h6 := hcyc.eq_zero_of_mem_of_apply_eq_zero htr
      (sub_mem (mul_mem (hL h) hmG) (mul_mem hmG (hL h)))
      (by rw [sub_apply, h5, sub_self])
    exact sub_eq_zero.mp h6
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_comm K hICC (mul_rightRegular_of_mem_groupVN hmG) hcomm
  -- so `star n` is a multiple of `λ g`, which is not in `L(K)` unless the multiple is zero
  have hn2 : star n = c • leftRegular G g := by
    have h7 := congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T * leftRegular G g) hc
    simp only [mul_assoc, ← leftRegular_mul, inv_mul_cancel, leftRegular_one, mul_one,
      smul_mul_assoc, one_mul] at h7
    exact h7
  have hc0 : c = 0 := by
    have h8 := apply_delta_one_eq_zero_of_notMem (star_mem hn) hg
    rw [hn2, smul_apply, leftRegular_delta, mul_one] at h8
    have h9 : (c • (delta g : GroupL2 G)) g = c := by
      show c * (delta g : GroupL2 G) g = c
      rw [delta_apply_self, mul_one]
    rwa [h9] at h8
  -- then `u` kills `δ_1`, against `star u * u = 1`
  have hu0 : u (delta 1) = 0 := by
    rw [hum, TracialVector.rmul_self hcyc hbal hmG, hc, hc0, zero_smul,
      zero_apply]
  have h10 := congrArg (fun T : GroupL2 G →L[ℂ] GroupL2 G => T (delta 1) 1) hu1
  simp only [mul_apply_eq_comp, hu0, map_zero, one_apply_eq_self] at h10
  rw [delta_apply_self] at h10
  exact zero_ne_one h10

end FixedPoints

section RegularWreath

/-- **Fixed points of an arbitrary finite group of outer automorphisms.** For every finite
group `Q` there are a factor `M` of type II₁ and a unitary representation `W` of `Q` on its
Hilbert space such that conjugation by each `W q` preserves `M`, is not implemented by a unitary
of `M` unless `q = 1`, and the fixed point algebra `N` of these automorphisms is a factor of
type II₁ with `[M : N]` the order of `Q`. Here `N` is the von Neumann algebra of the wreath
product of the group of the permutations of `ℕ` by `Q`, `M` is its basic construction over the
von Neumann algebra of the base group, and `Q` acts by right translations. -/
theorem exists_isIIOneFactor_fixedPoints (Q : Type) [Group Q] [Fintype Q] :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (N M : VonNeumannAlgebra K) (W : Q → K →L[ℂ] K),
      N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
      W 1 = 1 ∧ (∀ q q', W (q * q') = W q * W q') ∧ (∀ q, star (W q) = W q⁻¹) ∧
      (∀ q, ∀ x ∈ M, W q * x * W q⁻¹ ∈ M) ∧
      (∀ q, q ≠ 1 → ¬ ∃ u ∈ M, star u * u = 1 ∧ u * star u = 1 ∧
        ∀ x ∈ M, W q * x * W q⁻¹ = u * x * star u) ∧
      (∀ x, x ∈ N ↔ x ∈ M ∧ ∀ q, W q * x = x * W q) ∧
      VonNeumannAlgebra.jonesIndex N M = Fintype.card Q := by
  classical
  have hICC : ∀ x : (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q, x ≠ 1 →
      {k : (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q | ∃ h ∈ (SemidirectProduct.rightHom :
        (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q →* Q).ker, k = h * x * h⁻¹}.Infinite :=
    infinite_conj_ker_rightHom_of_faithful (fun p hp =>
      (perm_conjClass_infinite p hp).mono fun τ hτ => by
        obtain ⟨ρ, -, e⟩ := hτ
        exact ⟨ρ, e⟩)
  have hne : ∃ g ∈ (SemidirectProduct.rightHom :
      (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q →* Q).ker, g ≠ 1 := by
    refine ⟨SemidirectProduct.inl fun _ => Equiv.swap 0 1,
      MonoidHom.mem_ker.2 (SemidirectProduct.rightHom_inl _), fun h => ?_⟩
    have h1 := congrArg
      (fun k : (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q => k.left 1 0) h
    simp at h1
  have hidx := (crossedProduct_groupVN_ker
    (SemidirectProduct.rightHom : (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q →* Q)
    SemidirectProduct.inr SemidirectProduct.rightHom_inr).2.2.2.2.2.2
  have hM := isIIOneFactor_groupVN_of_le (Λ := ⊤) le_top hne hICC
  have hN := isIIOneFactor_groupVN_of_le le_rfl hne hICC
  obtain ⟨-, hP, hPidx⟩ := TracialVector.isIIOneFactor_basicConstruction_of_jonesIndex_ne_top
    hN.1 hM (isTrace_groupVN ⊤) (groupVN_mono le_top) isCyclic_groupVN_top (fun x _ => rfl)
    (by rw [hidx]; exact ENNReal.natCast_ne_top _)
  refine ⟨_, inferInstance, inferInstance, inferInstance, _, _,
    fun q => rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q),
    hM, hP, ?_, fun q q' => ?_, fun q => ?_, fun q x hx => ?_, fun q hq => ?_, fun x => ?_, ?_⟩
  · show rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr 1) = 1
    rw [map_one, rightRegular_one]
  · show rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr (q * q'))
      = rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q)
        * rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q')
    rw [map_mul, rightRegular_mul]
  · show star (rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q))
      = rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q⁻¹)
    rw [star_rightRegular, map_inv]
  · show rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q) * x
      * rightRegular ((Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) (SemidirectProduct.inr q⁻¹) ∈ _
    rw [map_inv]
    exact rightRegular_mul_mul_rightRegular_inv_mem _ _ hx
  · have hq' : (SemidirectProduct.inr q : (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q) ∉
        (SemidirectProduct.rightHom : (Q → Equiv.Perm ℕ) ⋊[mulAutArrow] Q →* Q).ker := by
      rw [MonoidHom.mem_ker, SemidirectProduct.rightHom_inr]
      exact hq
    have := not_exists_unitary_rightRegular_mul_mul_eq _ hICC hq'
    rwa [← map_inv] at this
  · exact mem_groupVN_top_iff_mem_basicConstruction _ _ SemidirectProduct.rightHom_inr
  · rw [hPidx, hidx]

end RegularWreath

end GroupVonNeumann
