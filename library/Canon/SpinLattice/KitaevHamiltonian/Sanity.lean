import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb
import Canon.Lemmas.Quantum.PauliProduct
import Canon.SpinLattice.KitaevHamiltonian

/-!
# Tests for the Kitaev honeycomb model

* The honeycomb lattice: every link joins an even site to an odd site, every site has one link
  of each of the three types (`IsLink.right_unique`, `IsLink.left_unique`,
  `exists_isLink_of_even`, `exists_isLink_of_odd`), the type of a link is determined by its two
  sites (`IsLink.type_unique`), the lattice is invariant under the translations
  (`isLink_translate`), the links bound hexagons (`isLink_hexagon`), and they are the links of
  the honeycomb lattice `HoneycombLattice.linkEnds` (`isLink_iff_exists_link`).
* The Pauli operators `pauli α j` are `σˣ`, `σʸ`, `σᶻ` at the spin `j`: Hermitian, of square
  `1`, with `σˣ σʸ = i σᶻ`.
* The Hamiltonian is Hermitian (`star_kitaevHamiltonian`) and additive in the parameters; it is
  zero for no spin, one spin and for even sites only; for the two spins of a link of the type
  `α` it is `-J_α σ_j^α σ_k^α` (`kitaevHamiltonian_pair`): for a `z`-link equal spins have the
  energy `-J_z` and opposite spins the energy `J_z` (`kitaevHamiltonian_zPair_single`), for an
  `x`-link it flips both spins (`kitaevHamiltonian_xPair_single`); for an even site and its
  three neighbours it is the sum of the three terms of the three links
  (`kitaevHamiltonian_starSites`).
* The expression `ofSpins` in any family of operators is carried by algebra homomorphisms to
  the expression in the images (`map_ofSpins`).
-/

namespace SpinLattice.kitaevHamiltonian

open Quantum

/-! ### The honeycomb lattice -/

section Lattice

/-- The `x`-link of the even site of the cell `p` goes to the odd site of the cell
`p - (1, 0)`. -/
theorem isLink_x (p : ℤ × ℤ) : IsLink 0 (p, 0) ((p.1 - 1, p.2), 1) :=
  ⟨rfl, Prod.ext (Prod.ext (sub_eq_add_neg _ _) (add_zero _).symm) rfl⟩

/-- The `y`-link of the even site of the cell `p` goes to the odd site of the cell
`p - (0, 1)`. -/
theorem isLink_y (p : ℤ × ℤ) : IsLink 1 (p, 0) ((p.1, p.2 - 1), 1) :=
  ⟨rfl, Prod.ext (Prod.ext (add_zero _).symm (sub_eq_add_neg _ _)) rfl⟩

/-- The `z`-link of the even site of the cell `p` goes to the odd site of the same cell. -/
theorem isLink_z (p : ℤ × ℤ) : IsLink 2 (p, 0) (p, 1) :=
  ⟨rfl, by simp⟩

/-- A link starts at an even site. -/
theorem IsLink.even {α : Fin 3} {j k : Site} (h : IsLink α j k) : j.2 = 0 :=
  h.1

/-- A link ends at an odd site. -/
theorem IsLink.odd {α : Fin 3} {j k : Site} (h : IsLink α j k) : k.2 = 1 := by
  rw [h.2]

/-- The two sites of a link are different. -/
theorem IsLink.ne {α : Fin 3} {j k : Site} (h : IsLink α j k) : j ≠ k := fun e => by
  have h1 := h.odd
  rw [← e, h.even] at h1
  exact absurd h1 (by decide)

/-- An even site has one link of each type: two links of the same type from the same even site
end at the same odd site. -/
theorem IsLink.right_unique {α : Fin 3} {j k k' : Site} (h : IsLink α j k) (h' : IsLink α j k') :
    k = k' :=
  h.2.trans h'.2.symm

/-- An odd site has one link of each type: two links of the same type to the same odd site
start at the same even site. -/
theorem IsLink.left_unique {α : Fin 3} {j j' k : Site} (h : IsLink α j k) (h' : IsLink α j' k) :
    j = j' := by
  have e := h.2.symm.trans h'.2
  have e1 : j.1 = j'.1 := add_right_cancel (congrArg Prod.fst e)
  exact Prod.ext e1 (h.1.trans h'.1.symm)

/-- The three links of an even site end at three different odd sites: the type of a link is
determined by its two sites. -/
theorem IsLink.type_unique {α β : Fin 3} {j k : Site} (h : IsLink α j k) (h' : IsLink β j k) :
    α = β := by
  have e := h.2.symm.trans h'.2
  have e1 : (![(-1, 0), (0, -1), (0, 0)] α : ℤ × ℤ) = ![(-1, 0), (0, -1), (0, 0)] β :=
    add_left_cancel (congrArg Prod.fst e)
  revert e1
  fin_cases α <;> fin_cases β <;> simp

/-- Every even site has a link of each of the three types. -/
theorem exists_isLink_of_even (α : Fin 3) {j : Site} (hj : j.2 = 0) : ∃ k, IsLink α j k :=
  ⟨_, hj, rfl⟩

/-- Every odd site has a link of each of the three types. -/
theorem exists_isLink_of_odd (α : Fin 3) {k : Site} (hk : k.2 = 1) : ∃ j, IsLink α j k :=
  ⟨(k.1 - ![(-1, 0), (0, -1), (0, 0)] α, 0), rfl, Prod.ext (by simp) hk⟩

/-- The lattice is invariant under the translations by the vectors of `ℤ × ℤ`, which keep the
two sublattices and the types of the links. -/
theorem isLink_translate (v : ℤ × ℤ) (α : Fin 3) (j k : Site) :
    IsLink α (j.1 + v, j.2) (k.1 + v, k.2) ↔ IsLink α j k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Prod.ext ?_ (show k.2 = 1 from congrArg Prod.snd h2)⟩
    have h3 : k.1 + v = j.1 + v + ![(-1, 0), (0, -1), (0, 0)] α := congrArg Prod.fst h2
    rw [add_right_comm] at h3
    exact add_right_cancel h3
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, add_right_comm]

/-- The links tile the plane by hexagons: the six sites `(p, 0)`, `(p, 1)`, `(p + (1, 0), 0)`,
`(p + (1, -1), 1)`, `(p + (1, -1), 0)`, `(p + (0, -1), 1)` are joined in a circle by links of
the types `z`, `x`, `y`, `z`, `x`, `y`. -/
theorem isLink_hexagon (p : ℤ × ℤ) :
    IsLink 2 (p, 0) (p, 1) ∧ IsLink 0 ((p.1 + 1, p.2), 0) (p, 1) ∧
      IsLink 1 ((p.1 + 1, p.2), 0) ((p.1 + 1, p.2 - 1), 1) ∧
      IsLink 2 ((p.1 + 1, p.2 - 1), 0) ((p.1 + 1, p.2 - 1), 1) ∧
      IsLink 0 ((p.1 + 1, p.2 - 1), 0) ((p.1, p.2 - 1), 1) ∧
      IsLink 1 (p, 0) ((p.1, p.2 - 1), 1) :=
  ⟨isLink_z p, ⟨rfl, by simp⟩, ⟨rfl, by simp [sub_eq_add_neg]⟩, isLink_z _, ⟨rfl, by simp⟩,
    isLink_y p⟩

/-- The shifts of the cells along the links of the honeycomb lattice, for the plane
`ℤ × ℤ` of cells. -/
theorem linkShift_plane (α : Fin 3) :
    (HoneycombLattice.linkShift α : ZMod 0 × ZMod 0) =
      (![(-1, 0), (0, -1), (0, 0)] α : ℤ × ℤ) := by
  fin_cases α <;> rfl

/-- The links are those of the honeycomb lattice `HoneycombLattice.linkEnds`,
for the plane `ℤ × ℤ` of cells: a link of the type `α` joins `j` to `k` exactly when they are
the even and the odd end of the link `(p, α)` of some cell `p`. -/
theorem isLink_iff_exists_link (α : Fin 3) (j k : Site) :
    IsLink α j k ↔ ∃ e : HoneycombLattice.Link 0 0,
      e.2 = α ∧ HoneycombLattice.evenEnd e = j ∧ HoneycombLattice.oddEnd e = k := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(j.1, α), rfl, Prod.ext rfl h1.symm, ?_⟩
    rw [h2]
    exact Prod.ext (congrArg (fun v : ℤ × ℤ => j.1 + v) (linkShift_plane α)) rfl
  · rintro ⟨⟨p, β⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, Prod.ext (congrArg (fun v : ZMod 0 × ZMod 0 => p + v) (linkShift_plane β)) rfl⟩

end Lattice

/-! ### The Pauli operators -/

section Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of the type `x` is `σˣ`. -/
theorem pauli_zero (j : ι) : pauli 0 j = pauliX j :=
  rfl

/-- The operator of the type `y` is `σʸ`. -/
theorem pauli_one (j : ι) : pauli 1 j = pauliY j :=
  rfl

/-- The operator of the type `z` is `σᶻ`. -/
theorem pauli_two (j : ι) : pauli 2 j = pauliZ j :=
  rfl

/-- The Pauli operators are Hermitian. -/
theorem star_pauli (α : Fin 3) (j : ι) : star (pauli α j) = pauli α j := by
  fin_cases α
  · exact star_pauliX j
  · exact star_pauliY j
  · exact star_pauliZ j

/-- The Pauli operators have square `1`. -/
theorem pauli_mul_self (α : Fin 3) (j : ι) : pauli α j * pauli α j = 1 := by
  fin_cases α
  · exact pauliX_mul_self j
  · exact pauliY_mul_self j
  · exact pauliZ_mul_self j

/-- Two Pauli operators of the same type commute. -/
theorem pauli_mul_comm (α : Fin 3) (j k : ι) : pauli α j * pauli α k = pauli α k * pauli α j := by
  fin_cases α
  · exact pauliX_mul_pauliX_comm j k
  · exact pauliY_mul_pauliY_comm j k
  · exact pauliZ_mul_pauliZ_comm j k

/-- At one spin, `σˣ σʸ = i σᶻ`. -/
theorem pauli_zero_mul_pauli_one (j : ι) : pauli 0 j * pauli 1 j = Complex.I • pauli 2 j := by
  change pauliX j * pauliY j = Complex.I • pauliZ j
  rw [pauliY_eq_pauliString, pauliString, ← pauliX_eq_pauliXString, ← pauliZ_eq_pauliZString,
    mul_smul_comm, ← mul_assoc, pauliX_mul_self, one_mul]

end Pauli

/-! ### The Hamiltonian -/

section Hamiltonian

variable {A : Type*} [Ring A]

/-- In the sum over the odd sites joined to an even site by a link of a given type there is
one term. -/
theorem sum_ite_isLink {Λ : Finset Site} {α : Fin 3} {j k : Λ} (h : IsLink α j k) (f : Λ → A) :
    (∑ b : Λ, if IsLink α j b then f b else 0) = f k := by
  rw [Finset.sum_eq_single k, if_pos h]
  · intro b _ hb
    exact if_neg fun h' => hb (Subtype.ext (h'.right_unique h))
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- The sum over the sites joined to a site without links of a given type is zero. -/
theorem sum_ite_isLink_eq_zero {Λ : Finset Site} {α : Fin 3} {j : Λ}
    (h : ∀ b : Λ, ¬IsLink α j b) (f : Λ → A) :
    (∑ b : Λ, if IsLink α j b then f b else 0) = 0 :=
  Finset.sum_eq_zero fun b _ => if_neg (h b)

/-- Between the two sites of a link of the type `α` there is no other link: the sum over the
links of the type `β` between them has one term if `β = α` and no term if not. -/
theorem sum_sum_isLink_pair {α : Fin 3} {j k : Site} (h : IsLink α j k) (β : Fin 3)
    (f : ({j, k} : Finset Site) → ({j, k} : Finset Site) → A) :
    (∑ a : ({j, k} : Finset Site), ∑ b : ({j, k} : Finset Site),
      if IsLink β a b then f a b else 0) =
      if β = α then f ⟨j, Finset.mem_insert_self j _⟩
        ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ else 0 := by
  have key : ∀ a b : ({j, k} : Finset Site), IsLink β a b →
      β = α ∧ a = ⟨j, Finset.mem_insert_self j _⟩ ∧
        b = ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ := by
    intro a b hb
    have ha : (a : Site) = j := by
      rcases Finset.mem_insert.1 a.2 with e | e
      · exact e
      · have h1 := hb.even
        rw [Finset.mem_singleton.1 e, h.odd] at h1
        exact absurd h1 (by decide)
    have hb' : (b : Site) = k := by
      rcases Finset.mem_insert.1 b.2 with e | e
      · have h1 := hb.odd
        rw [e, h.even] at h1
        exact absurd h1 (by decide)
      · exact Finset.mem_singleton.1 e
    rw [ha, hb'] at hb
    exact ⟨hb.type_unique h, Subtype.ext ha, Subtype.ext hb'⟩
  by_cases hβ : β = α
  · subst hβ
    rw [if_pos rfl, Finset.sum_eq_single ⟨j, Finset.mem_insert_self j _⟩, sum_ite_isLink
      (k := ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩) h]
    · intro a _ ha
      exact sum_ite_isLink_eq_zero (fun b hb => ha (key a b hb).2.1) _
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [if_neg hβ]
    exact Finset.sum_eq_zero fun a _ =>
      sum_ite_isLink_eq_zero (fun b hb => hβ (key a b hb).1) _

variable [Algebra ℂ A] (J : Fin 3 → ℝ)

/-- The expression of the Hamiltonian is zero for a set of sites without links. -/
theorem ofSpins_eq_zero {Λ : Finset Site} (h : ∀ α, ∀ j ∈ Λ, ∀ k ∈ Λ, ¬IsLink α j k)
    (σ : Fin 3 → Λ → A) : ofSpins J Λ σ = 0 := by
  rw [ofSpins, Finset.sum_eq_zero, neg_zero]
  intro α _
  rw [Finset.sum_eq_zero, smul_zero]
  exact fun j _ => sum_ite_isLink_eq_zero (fun k => h α j j.2 k k.2) _

/-- The expression of the Hamiltonian is additive in the parameters `J`. -/
theorem ofSpins_add (J' : Fin 3 → ℝ) (Λ : Finset Site) (σ : Fin 3 → Λ → A) :
    ofSpins (J + J') Λ σ = ofSpins J Λ σ + ofSpins J' Λ σ := by
  simp only [ofSpins, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
    neg_add]

/-- An algebra homomorphism carries the expression of the Hamiltonian in the operators `σ_j^α`
to the expression in their images. -/
theorem map_ofSpins {B : Type*} [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (Λ : Finset Site)
    (σ : Fin 3 → Λ → A) : φ (ofSpins J Λ σ) = ofSpins J Λ fun α j => φ (σ α j) := by
  simp only [ofSpins, map_neg, map_sum, map_smul, apply_ite φ, map_mul, map_zero]

/-- The expression of the Hamiltonian for the two sites of a link of the type `α` has the
single term `-J_α σ_j^α σ_k^α`: the link is taken once. -/
theorem ofSpins_pair {α : Fin 3} {j k : Site} (h : IsLink α j k)
    (σ : Fin 3 → ({j, k} : Finset Site) → A) :
    ofSpins J {j, k} σ = -((J α : ℂ) • (σ α ⟨j, Finset.mem_insert_self j _⟩ *
      σ α ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩)) := by
  simp only [ofSpins, sum_sum_isLink_pair h, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The Hamiltonian of no spin is zero. -/
theorem kitaevHamiltonian_empty : kitaevHamiltonian J ∅ = 0 :=
  ofSpins_eq_zero J (fun _ _ hj => absurd hj (Finset.notMem_empty _)) _

/-- The Hamiltonian of one spin is zero: a site is not linked to itself. -/
theorem kitaevHamiltonian_singleton (j : Site) : kitaevHamiltonian J {j} = 0 :=
  ofSpins_eq_zero J (fun _ _ ha _ hb h => h.ne
    ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm)) _

/-- The Hamiltonian of a set of even sites is zero: the links join even sites to odd sites. -/
theorem kitaevHamiltonian_eq_zero_of_even {Λ : Finset Site} (h : ∀ j ∈ Λ, j.2 = 0) :
    kitaevHamiltonian J Λ = 0 :=
  ofSpins_eq_zero J (fun _ _ _ k hk hl => absurd (hl.odd.symm.trans (h k hk)) (by decide)) _

/-- The Hamiltonian of the two spins of a link of the type `α` is `-J_α σ_j^α σ_k^α`. -/
theorem kitaevHamiltonian_pair {α : Fin 3} {j k : Site} (h : IsLink α j k) :
    kitaevHamiltonian J {j, k} = -((J α : ℂ) • (pauli α ⟨j, Finset.mem_insert_self j _⟩ *
      pauli α ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩)) :=
  ofSpins_pair J h _

/-- The Hamiltonian is additive in the parameters `J`. -/
theorem kitaevHamiltonian_add (J' : Fin 3 → ℝ) (Λ : Finset Site) :
    kitaevHamiltonian (J + J') Λ = kitaevHamiltonian J Λ + kitaevHamiltonian J' Λ :=
  ofSpins_add J J' Λ _

/-- The Hamiltonian is Hermitian. -/
theorem star_kitaevHamiltonian (Λ : Finset Site) :
    star (kitaevHamiltonian J Λ) = kitaevHamiltonian J Λ := by
  have hterm : ∀ (α : Fin 3) (j k : Λ), ContinuousLinearMap.adjoint
      (pauli α j * pauli α k) = pauli α j * pauli α k := by
    intro α j k
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pauli,
      star_pauli, ← ContinuousLinearMap.mul_def, pauli_mul_comm]
    rfl
  rw [ContinuousLinearMap.star_eq_adjoint, kitaevHamiltonian, ofSpins]
  simp only [map_neg, map_sum, map_smulₛₗ, Complex.conj_ofReal,
    apply_ite ContinuousLinearMap.adjoint, map_zero, hterm]

end Hamiltonian

/-! ### Two spins and four spins -/

section Examples

variable (J : Fin 3 → ℝ)

/-- The two sites of the `z`-link of the cell `p`. -/
def zPair (p : ℤ × ℤ) : Finset Site :=
  {(p, 0), (p, 1)}

/-- The even site of the `z`-link of the cell `p`. -/
def zEven (p : ℤ × ℤ) : zPair p :=
  ⟨(p, 0), Finset.mem_insert_self _ _⟩

/-- The odd site of the `z`-link of the cell `p`. -/
def zOdd (p : ℤ × ℤ) : zPair p :=
  ⟨(p, 1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The Hamiltonian of the two spins of a `z`-link is `-J_z σ_j^z σ_k^z`. -/
theorem kitaevHamiltonian_zPair (p : ℤ × ℤ) :
    kitaevHamiltonian J (zPair p) = -((J 2 : ℂ) • (pauliZ (zEven p) * pauliZ (zOdd p))) :=
  kitaevHamiltonian_pair J (isLink_z p)

/-- A basis state of the two spins of a `z`-link is an eigenvector of the Hamiltonian: its
energy is `-J_z` if the two spins are equal and `J_z` if they are opposite. -/
theorem kitaevHamiltonian_zPair_single (p : ℤ × ℤ) (y : zPair p → ZMod 2) :
    kitaevHamiltonian J (zPair p) (EuclideanSpace.single y 1) =
      (if y (zEven p) = y (zOdd p) then -(J 2 : ℂ) else (J 2 : ℂ)) •
        EuclideanSpace.single y 1 := by
  rw [kitaevHamiltonian_zPair, _root_.neg_apply, smul_apply, mul_apply_eq_comp, pauliZ_single,
    pauliZ_single, smul_single, smul_single, neg_single]
  rcases bit_eq_zero_or_one (y (zEven p)) with h | h <;>
    rcases bit_eq_zero_or_one (y (zOdd p)) with h' | h' <;> simp [h, h']

/-- The Hamiltonian of the two spins of a `z`-link is not zero if `J_z` is not. -/
theorem kitaevHamiltonian_zPair_ne_zero (p : ℤ × ℤ) (hJ : J 2 ≠ 0) :
    kitaevHamiltonian J (zPair p) ≠ 0 := fun h => by
  have h1 := kitaevHamiltonian_zPair_single J p 0
  rw [h] at h1
  have h2 := congrArg (fun v : EuclideanSpace ℂ (zPair p → ZMod 2) => v.ofLp 0) h1
  simp [hJ] at h2

/-- The two sites of the `x`-link of the even site of the cell `p`. -/
def xPair (p : ℤ × ℤ) : Finset Site :=
  {(p, 0), ((p.1 - 1, p.2), 1)}

/-- The even site of the `x`-link. -/
def xEven (p : ℤ × ℤ) : xPair p :=
  ⟨(p, 0), Finset.mem_insert_self _ _⟩

/-- The odd site of the `x`-link. -/
def xOdd (p : ℤ × ℤ) : xPair p :=
  ⟨((p.1 - 1, p.2), 1), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The Hamiltonian of the two spins of an `x`-link is `-J_x σ_j^x σ_k^x`: it flips the two
spins of a basis state. -/
theorem kitaevHamiltonian_xPair_single (p : ℤ × ℤ) (y : xPair p → ZMod 2) :
    kitaevHamiltonian J (xPair p) (EuclideanSpace.single y 1) =
      -(J 0 : ℂ) • EuclideanSpace.single (y + Pi.single (xOdd p) 1 + Pi.single (xEven p) 1) 1 := by
  have h : kitaevHamiltonian J (xPair p) =
      -((J 0 : ℂ) • (pauliX (xEven p) * pauliX (xOdd p))) :=
    kitaevHamiltonian_pair J (isLink_x p)
  rw [h, _root_.neg_apply, smul_apply, mul_apply_eq_comp, pauliX_single, pauliX_single,
    neg_smul]

/-- An even site and its three neighbours: the even site of the cell `p` and the odd sites of
the cells `p - (1, 0)`, `p - (0, 1)` and `p`. -/
def starSites (p : ℤ × ℤ) : Finset Site :=
  {(p, 0), ((p.1 - 1, p.2), 1), ((p.1, p.2 - 1), 1), (p, 1)}

/-- The even site of the four sites. -/
def starCentre (p : ℤ × ℤ) : starSites p :=
  ⟨(p, 0), by simp [starSites]⟩

/-- The end of the `x`-link of the even site. -/
def starX (p : ℤ × ℤ) : starSites p :=
  ⟨((p.1 - 1, p.2), 1), by simp [starSites]⟩

/-- The end of the `y`-link of the even site. -/
def starY (p : ℤ × ℤ) : starSites p :=
  ⟨((p.1, p.2 - 1), 1), by simp [starSites]⟩

/-- The end of the `z`-link of the even site. -/
def starZ (p : ℤ × ℤ) : starSites p :=
  ⟨(p, 1), by simp [starSites]⟩

/-- The Hamiltonian of the spins of an even site `j` and its three neighbours `k_x`, `k_y`,
`k_z` is `-(J_x σ_j^x σ_{k_x}^x + J_y σ_j^y σ_{k_y}^y + J_z σ_j^z σ_{k_z}^z)`: one term for
each of the three links of the site, of the three types. -/
theorem kitaevHamiltonian_starSites (p : ℤ × ℤ) :
    kitaevHamiltonian J (starSites p) =
      -((J 0 : ℂ) • (pauliX (starCentre p) * pauliX (starX p)) +
        (J 1 : ℂ) • (pauliY (starCentre p) * pauliY (starY p)) +
        (J 2 : ℂ) • (pauliZ (starCentre p) * pauliZ (starZ p))) := by
  have hodd : ∀ a : starSites p, a ≠ starCentre p → (a : Site).2 = 1 := by
    intro a ha
    have ha' := a.2
    simp only [starSites, Finset.mem_insert, Finset.mem_singleton] at ha'
    rcases ha' with e | e | e | e
    · exact absurd (Subtype.ext e) ha
    all_goals rw [e]
  have key : ∀ (α : Fin 3) (k : starSites p), IsLink α (starCentre p) k →
      (∑ j : starSites p, ∑ b : starSites p,
        if IsLink α j b then pauli α j * pauli α b else 0) =
        pauli α (starCentre p) * pauli α k := by
    intro α k hk
    rw [Finset.sum_eq_single (starCentre p), sum_ite_isLink hk]
    · intro a _ ha
      exact sum_ite_isLink_eq_zero
        (fun b hb => absurd (hb.even.symm.trans (hodd a ha)) (by decide)) _
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [kitaevHamiltonian, ofSpins, Fin.sum_univ_three, key 0 (starX p) (isLink_x p),
    key 1 (starY p) (isLink_y p), key 2 (starZ p) (isLink_z p)]
  rfl

end Examples

end SpinLattice.kitaevHamiltonian
