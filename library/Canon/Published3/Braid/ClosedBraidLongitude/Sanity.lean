/-
Tests for the longitudes of a closed braid.
-/
import Canon.Braid.ExponentSum
import Canon.Published3.Braid.ClosedBraidLongitude

/-!
# Tests for the longitudes of a closed braid

The longitudes of the closures of `σ`, `σ²` and `σ³` on two strands: an unknot with one crossing,
the Hopf link and the trefoil.  In the group of the closed braid a longitude commutes with its
meridian, and the exponents of the longitudes of all strands add up to the exponent sum of the
braid.  The longitudes of the ends of one component are conjugate, and linking numbers are
symmetric.
-/

namespace Published3.ClosedBraidLongitudeSanity

open Braid closedBraidLongitude

variable {n : ℕ}

/-- A word with the two properties of the longitude of a strand is the longitude. -/
theorem strand_eq {β : BraidGroup n} {k : Fin n} {U : FreeGroup (Fin n)}
    (h : IsStrandLongitude β k U) : strand β k = U :=
  ((existsUnique_isStrandLongitude β k).choose_spec.2 U h).symm

/-- The generator of the braid group on two strands acts by Artin's endomorphism. -/
theorem artinRepresentation_σ (g : FreeGroup (Fin 2)) :
    artinRepresentation 2 (BraidGroup.σ 0) g = FreeGroup.artinHom 0 1 g := by
  rw [artinRepresentation, BraidGroup.lift_σ]
  rfl

/-- The generator transposes the strands. -/
theorem toPerm_σ : BraidGroup.toPerm 2 (BraidGroup.σ 0) = Equiv.swap 0 1 :=
  BraidGroup.toPerm_σ_eq_swap (n := 2) 0

/-- The longitude of a component of a braid on two strands whose ends are transposed. -/
theorem closedBraidLongitude_of_swap {β : BraidGroup 2}
    (h : BraidGroup.toPerm 2 β = Equiv.swap 0 1) :
    closedBraidLongitude β 0 = strand β 0 * strand β 1 := by
  have hl : List.iterate (BraidGroup.toPerm 2 β) 0
      (Finset.card {j | (BraidGroup.toPerm 2 β).SameCycle 0 j}) = [0, 1] := by
    rw [h]
    decide +kernel
  rw [closedBraidLongitude, hl]
  simp

/-- The longitude of a component of a pure braid on two strands. -/
theorem closedBraidLongitude_of_one {β : BraidGroup 2} (h : BraidGroup.toPerm 2 β = 1)
    (k : Fin 2) : closedBraidLongitude β k = strand β k := by
  have hl : List.iterate (BraidGroup.toPerm 2 β) k
      (Finset.card {j | (BraidGroup.toPerm 2 β).SameCycle k j}) = [k] := by
    rw [h]
    revert k
    decide +kernel
  rw [closedBraidLongitude, hl]
  simp

/-- Value. The closure of the generator `σ` on two strands is an unknot with one positive crossing.
Its longitude is the meridian `x_0`: the parallel in the plane winds once around the knot. -/
theorem closedBraidLongitude_σ :
    closedBraidLongitude (BraidGroup.σ (n := 2) 0) 0 = .of 0 := by
  have h0 : IsStrandLongitude (BraidGroup.σ (n := 2) 0) 0 (.of 0) := by
    rw [IsStrandLongitude, toPerm_σ, artinRepresentation_σ]
    decide +kernel
  have h1 : IsStrandLongitude (BraidGroup.σ (n := 2) 0) 1 1 := by
    rw [IsStrandLongitude, toPerm_σ, artinRepresentation_σ]
    decide +kernel
  rw [closedBraidLongitude_of_swap toPerm_σ, strand_eq h0, strand_eq h1, mul_one]

/-- Value. The closure of `σ²` is the Hopf link: the longitude of each component is a meridian of
the other one. -/
theorem closedBraidLongitude_hopfLink :
    closedBraidLongitude (BraidGroup.σ (n := 2) 0 ^ 2) 0 = .of 0 * .of 1 * (.of 0)⁻¹ ∧
      closedBraidLongitude (BraidGroup.σ (n := 2) 0 ^ 2) 1 = .of 0 := by
  have hp : BraidGroup.toPerm 2 (BraidGroup.σ 0 ^ 2) = 1 := by
    rw [map_pow, toPerm_σ]
    decide
  have ha : ∀ g, artinRepresentation 2 (BraidGroup.σ 0 ^ 2) g =
      FreeGroup.artinHom 0 1 (FreeGroup.artinHom 0 1 g) := fun g => by
    rw [sq, map_mul, MulAut.mul_apply, artinRepresentation_σ, artinRepresentation_σ]
  constructor
  · refine (closedBraidLongitude_of_one hp 0).trans (strand_eq ?_)
    rw [IsStrandLongitude, hp, ha]
    decide +kernel
  · refine (closedBraidLongitude_of_one hp 1).trans (strand_eq ?_)
    rw [IsStrandLongitude, hp, ha]
    decide +kernel

/-- Value. The longitude of the trefoil, the closure of `σ³`: its exponent sum is the number `3` of
positive crossings. -/
theorem closedBraidLongitude_trefoil :
    closedBraidLongitude (BraidGroup.σ (n := 2) 0 ^ 3) 0 =
      .of 0 * .of 1 * .of 0 * (.of 1)⁻¹ * (.of 0 * .of 1 * (.of 0)⁻¹) := by
  have hp : BraidGroup.toPerm 2 (BraidGroup.σ 0 ^ 3) = Equiv.swap 0 1 := by
    rw [map_pow, toPerm_σ]
    decide
  have ha : ∀ g, artinRepresentation 2 (BraidGroup.σ 0 ^ 3) g =
      FreeGroup.artinHom 0 1 (FreeGroup.artinHom 0 1 (FreeGroup.artinHom 0 1 g)) := fun g => by
    rw [pow_succ, sq, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, artinRepresentation_σ,
      artinRepresentation_σ, artinRepresentation_σ]
  have h0 : IsStrandLongitude (BraidGroup.σ (n := 2) 0 ^ 3) 0
      (.of 0 * .of 1 * .of 0 * (.of 1)⁻¹) := by
    rw [IsStrandLongitude, hp, ha]
    decide +kernel
  have h1 : IsStrandLongitude (BraidGroup.σ (n := 2) 0 ^ 3) 1 (.of 0 * .of 1 * (.of 0)⁻¹) := by
    rw [IsStrandLongitude, hp, ha]
    decide +kernel
  rw [closedBraidLongitude_of_swap hp, strand_eq h0, strand_eq h1]

/-- A permutation brings a point back after as many steps as its cycle has points. -/
theorem iterate_card_sameCycle (s : Equiv.Perm (Fin n)) (a : Fin n) :
    (⇑s)^[Finset.card {b | s.SameCycle a b}] a = a := by
  have ha : a ∈ Function.periodicPts s := Function.Injective.mem_periodicPts s.injective a
  have h : (Finset.univ.filter fun b => s.SameCycle a b) =
      ((List.range (Function.minimalPeriod s a)).map fun k => (⇑s)^[k] a).toFinset := by
    ext b
    rw [List.mem_toFinset, Finset.mem_filter]
    have hb := Function.mem_periodicOrbit_iff ha (y := b)
    rw [Function.periodicOrbit, Cycle.mem_coe_iff] at hb
    rw [hb]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      exact ⟨i, by rw [← hi, ← Equiv.Perm.iterate_eq_pow]⟩
    · rintro ⟨i, hi⟩
      exact ⟨Finset.mem_univ b, i, by rw [zpow_natCast, ← hi, ← Equiv.Perm.iterate_eq_pow]⟩
  rw [h, List.toFinset_card_of_nodup (Cycle.nodup_coe_iff.mp (Function.nodup_periodicOrbit)),
    List.length_map, List.length_range]
  exact Function.isPeriodicPt_minimalPeriod s a

/-- Property. In the group of the closed braid, with a generator `x_k` for every strand and the
relations `x_k = β(x_k)`, the longitude commutes with the meridian `x_k`. -/
theorem commute_closedBraidLongitude (β : BraidGroup n) (k : Fin n) :
    Commute (PresentedGroup.mk
        (Set.range fun j => (FreeGroup.of j)⁻¹ * artinRepresentation n β (FreeGroup.of j))
        (closedBraidLongitude β k))
      (PresentedGroup.of k) := by
  set rels := Set.range fun j => (FreeGroup.of j)⁻¹ * artinRepresentation n β (FreeGroup.of j)
  have h : ∀ k, SemiconjBy (PresentedGroup.mk rels (strand β k))
      (PresentedGroup.of (rels := rels) (BraidGroup.toPerm n β k)) (PresentedGroup.of k) := by
    intro k
    have h1 : PresentedGroup.mk rels
        ((FreeGroup.of k)⁻¹ * artinRepresentation n β (FreeGroup.of k)) = 1 :=
      PresentedGroup.one_of_mem ⟨k, rfl⟩
    rw [(existsUnique_isStrandLongitude β k).choose_spec.1.1, map_mul, map_inv, inv_mul_eq_one,
      map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq] at h1
    exact h1.symm
  have h2 := Commute.list_prod_map_iterate h
    (iterate_card_sameCycle (BraidGroup.toPerm n β) k)
  rw [closedBraidLongitude, map_list_prod, List.map_map, ← List.range_map_iterate, List.map_map]
  exact h2

/-- The exponent sum of all generators in a word. -/
def total (n : ℕ) : FreeGroup (Fin n) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

/-- Property. The exponent sums of the longitudes of all strands add up to the exponent sum of the
braid, the number of its crossings counted with signs. -/
theorem prod_total_strand (β : BraidGroup n) :
    ∏ k, total n (strand β k) = BraidGroup.exponentSum n β := by
  have htotal : ∀ (β : BraidGroup n) g, total n (artinRepresentation n β g) = total n g := by
    intro β g
    refine DFunLike.congr_fun (f := (total n).comp (artinRepresentation n β).toMonoidHom)
      (FreeGroup.ext_hom _ _ fun k => ?_) g
    obtain ⟨U, hU, -⟩ := exists_isStrandLongitude β k
    change total n (artinRepresentation n β (FreeGroup.of k)) = _
    rw [hU, map_mul, map_mul, map_inv, mul_inv_cancel_comm, total, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
  let φ : BraidGroup n →* Multiplicative ℤ := MonoidHom.mk' (fun β => ∏ k, total n (strand β k)) (by
    intro β γ
    have h : ∀ k, total n (strand (β * γ) k) =
        total n (strand γ k) * total n (strand β (BraidGroup.toPerm n γ k)) := fun k => by
      rw [strand_eq ((existsUnique_isStrandLongitude γ k).choose_spec.1.mul
        (exists_isStrandLongitude β) (existsUnique_isStrandLongitude β _).choose_spec.1), map_mul,
        htotal]
      rfl
    rw [Finset.prod_congr rfl fun k _ => h k, Finset.prod_mul_distrib,
      Equiv.prod_comp (BraidGroup.toPerm n γ) fun k => total n (strand β k), mul_comm])
  refine DFunLike.congr_fun (f := φ) (BraidGroup.hom_ext fun i => ?_) β
  have hi := i.isLt
  change ∏ k, total n (strand (BraidGroup.σ i) k) = _
  rw [BraidGroup.exponentSum, BraidGroup.lift_σ,
    Finset.prod_eq_single (⟨i.val, by omega⟩ : Fin n)]
  · rw [strand_eq (isStrandLongitude_σ i _), if_pos rfl, total, FreeGroup.lift_apply_of]
  · intro k _ hk
    rw [strand_eq (isStrandLongitude_σ i k), if_neg fun h => hk (Fin.ext h), map_one]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The closure of the trivial braid has trivial longitudes. -/
theorem closedBraidLongitude_one (k : Fin n) : closedBraidLongitude (1 : BraidGroup n) k = 1 := by
  have h : strand (1 : BraidGroup n) = fun _ => 1 :=
    funext fun k => strand_eq (by simp [IsStrandLongitude])
  rw [closedBraidLongitude, h]
  simp

/-- Value. The closure of `σ⁻¹` is an unknot with one negative crossing: the parallel in the plane
winds around the knot once in the other direction. -/
theorem closedBraidLongitude_σ_inv :
    closedBraidLongitude (BraidGroup.σ (n := 2) 0)⁻¹ 0 = (.of 1)⁻¹ := by
  have hp : BraidGroup.toPerm 2 (BraidGroup.σ 0)⁻¹ = Equiv.swap 0 1 := by
    rw [map_inv, toPerm_σ, Equiv.swap_inv]
  have ha : ∀ g, artinRepresentation 2 (BraidGroup.σ 0)⁻¹ (FreeGroup.artinHom 0 1 g) = g :=
    fun g => by rw [← artinRepresentation_σ, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      MulAut.one_apply]
  have h0 : IsStrandLongitude (BraidGroup.σ (n := 2) 0)⁻¹ 0 1 := by
    refine ⟨?_, map_one _⟩
    rw [hp, ← ha (1 * _ * _)]
    congr 1
  have h1 : IsStrandLongitude (BraidGroup.σ (n := 2) 0)⁻¹ 1 (.of 1)⁻¹ := by
    rw [IsStrandLongitude, hp, ← ha ((FreeGroup.of 1)⁻¹ * _ * _)]
    refine ⟨congrArg _ ?_, ?_⟩ <;> decide +kernel
  rw [closedBraidLongitude_of_swap hp, strand_eq h0, strand_eq h1, one_mul]

/-- Property. The longitude does not depend on the end through which a component is entered, up to
conjugation: at the next end it is conjugated by the longitude of the strand in between. -/
theorem closedBraidLongitude_toPerm (β : BraidGroup n) (k : Fin n) :
    closedBraidLongitude β (BraidGroup.toPerm n β k) =
      (strand β k)⁻¹ * closedBraidLongitude β k * strand β k := by
  set s := BraidGroup.toPerm n β
  have hc : Finset.card {j | s.SameCycle (s k) j} = Finset.card {j | s.SameCycle k j} := by
    simp only [Equiv.Perm.sameCycle_apply_left]
  obtain ⟨m, hm⟩ : ∃ m, Finset.card {j | s.SameCycle k j} = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.2 ⟨k, by simp [Equiv.Perm.SameCycle.refl]⟩)
  have h := iterate_card_sameCycle s k
  rw [hm] at h
  have h1 : List.iterate s k (m + 1) = k :: List.iterate s (s k) m := rfl
  have h2 : List.iterate s (s k) (m + 1) = List.iterate s (s k) m ++ [k] := by
    rw [← List.range_map_iterate, List.range_succ, List.map_append, List.range_map_iterate,
      List.map_singleton, ← Function.iterate_succ_apply, h]
  rw [closedBraidLongitude, closedBraidLongitude, hc, hm, h1, h2]
  simp

/-- Property. The longitude of a strand of a product is made up of those of its two parts. -/
theorem strand_mul (β γ : BraidGroup n) (k : Fin n) :
    strand (β * γ) k =
      artinRepresentation n β (strand γ k) * strand β (BraidGroup.toPerm n γ k) :=
  strand_eq ((existsUnique_isStrandLongitude γ k).choose_spec.1.mul (exists_isStrandLongitude β)
    (existsUnique_isStrandLongitude β _).choose_spec.1)

/-- Property. Two strands that do not change places pass each other below equally often, counted
with signs; if they change places, the one that goes to the right passes below once more. -/
theorem exponent_strand (β : BraidGroup n) {i j : Fin n} (hij : i ≠ j) :
    (exponent (BraidGroup.toPerm n β j) (strand β i)).toAdd + (if j < i then 1 else 0) =
      (exponent (BraidGroup.toPerm n β i) (strand β j)).toAdd +
        if BraidGroup.toPerm n β j < BraidGroup.toPerm n β i then 1 else 0 := by
  have hmul : ∀ (β γ : BraidGroup n) (i j : Fin n),
      (exponent (BraidGroup.toPerm n (β * γ) j) (strand (β * γ) i)).toAdd =
        (exponent (BraidGroup.toPerm n γ j) (strand γ i)).toAdd +
          (exponent (BraidGroup.toPerm n β (BraidGroup.toPerm n γ j))
            (strand β (BraidGroup.toPerm n γ i))).toAdd := fun β γ i j => by
    rw [strand_mul, map_mul (exponent _), toAdd_mul, map_mul (BraidGroup.toPerm n),
      Equiv.Perm.mul_apply, exponent_artinRepresentation (exists_isStrandLongitude β)]
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ (n := n))) := by
    rw [BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  have hone : ∀ k, strand (1 : BraidGroup n) k = 1 := fun k =>
    strand_eq (by simp [IsStrandLongitude])
  induction hβ using Subgroup.closure_induction generalizing i j with
  | mem β h =>
    obtain ⟨a, rfl⟩ := h
    have ha := a.isLt
    have hexp : ∀ k l : Fin n, (exponent k (FreeGroup.of l)).toAdd = if l = k then 1 else 0 :=
      fun k l => by
        rw [exponent, FreeGroup.lift_apply_of, Pi.mulSingle_apply]
        split_ifs <;> simp_all
    rw [strand_eq (isStrandLongitude_σ a i), strand_eq (isStrandLongitude_σ a j),
      BraidGroup.toPerm_σ_eq_swap a]
    simp only [apply_ite (exponent _), map_one, apply_ite Multiplicative.toAdd, toAdd_one, hexp,
      Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def] at hij ⊢
    split_ifs <;> dsimp only at * <;> omega
  | one => simp [hone]
  | mul β γ _ _ hβ hγ =>
    have h1 := hγ hij
    have h2 := hβ ((BraidGroup.toPerm n γ).injective.ne hij)
    rw [hmul, hmul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    omega
  | inv β _ hβ =>
    have h1 := hβ ((BraidGroup.toPerm n β⁻¹).injective.ne hij)
    have h2 := hmul β β⁻¹ i j
    have h3 := hmul β β⁻¹ j i
    have hinv : ∀ k, BraidGroup.toPerm n β (BraidGroup.toPerm n β⁻¹ k) = k := fun k => by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [mul_inv_cancel, hone, map_one, toAdd_one] at h2 h3
    rw [hinv, hinv] at h1
    rw [hinv] at h2 h3
    omega

/-- Property. Linking numbers are symmetric: in the closure of a pure braid, the exponent of the
meridian of the component `j` in the longitude of the component `i` is that of `i` in `j`. -/
theorem exponent_closedBraidLongitude_comm {β : BraidGroup n} (hβ : BraidGroup.toPerm n β = 1)
    (i j : Fin n) :
    exponent j (closedBraidLongitude β i) = exponent i (closedBraidLongitude β j) := by
  have hl : ∀ k, closedBraidLongitude β k = strand β k := fun k => by
    have h : Finset.card {j | (1 : Equiv.Perm (Fin n)).SameCycle k j} = 1 := by
      simp [Equiv.Perm.sameCycle_one, Finset.filter_eq]
    rw [closedBraidLongitude, hβ, h]
    simp
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have h := exponent_strand β hij
    rw [hβ] at h
    rw [hl, hl]
    exact Multiplicative.toAdd.injective (add_right_cancel h)

end Published3.ClosedBraidLongitudeSanity
