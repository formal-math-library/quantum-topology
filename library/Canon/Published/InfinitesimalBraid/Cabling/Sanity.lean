/-
Tests for the cabling maps between the Lie algebras of infinitesimal braids.
-/
import Canon.KashiwaraVergne.TanExp
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.StrandChord.Chords
import Canon.Published.InfinitesimalBraid.Cabling
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Tests for the cabling of infinitesimal braids

* The coproduct maps send `t_12` to `t_13 + t_23` and to `t_12 + t_13`; the simplicial maps and the
  permutations move the strands of the generators.
* Cabling twice is cabling along the composite of the two maps of strands.
* The maps agree with the maps of tangential derivations of Alekseev and Torossian, and with the
  cabling of chord diagrams.
-/

namespace Published.InfinitesimalBraid.CablingSanity

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra

section Values

/-- Value. Doubling the first of two strands sends `t_12` to `t_13 + t_23`. -/
theorem cabling_double_left :
    cabling ℤ ![some 0, some 0, some 1] (gen ℤ (0 : Fin 2) 1 (by decide)) =
      gen ℤ (0 : Fin 3) 2 (by decide) + gen ℤ (1 : Fin 3) 2 (by decide) := by
  rw [cabling_gen]
  simp [Finset.sum_filter, Fin.sum_univ_succ, genFamily]

/-- Value. Doubling the second of two strands sends `t_12` to `t_12 + t_13`. -/
theorem cabling_double_right :
    cabling ℤ ![some 0, some 1, some 1] (gen ℤ (0 : Fin 2) 1 (by decide)) =
      gen ℤ (0 : Fin 3) 1 (by decide) + gen ℤ (0 : Fin 3) 2 (by decide) := by
  rw [cabling_gen]
  simp [Finset.sum_filter, Fin.sum_univ_succ, genFamily]

/-- Value. Adding a third strand keeps `t_12`. -/
theorem cabling_add :
    cabling ℤ ![some 0, some 1, none] (gen ℤ (0 : Fin 2) 1 (by decide)) =
      gen ℤ (0 : Fin 3) 1 (by decide) := by
  rw [cabling_gen]
  simp [Finset.sum_filter, Fin.sum_univ_succ, genFamily]

/-- Value. If the first of three strands moves to the third place and the others move up, then
`t_12` goes to `t_31` and `t_23` to `t_12`. -/
theorem cabling_rotate :
    cabling ℤ ![some 1, some 2, some 0] (gen ℤ (0 : Fin 3) 1 (by decide)) =
        gen ℤ (2 : Fin 3) 0 (by decide) ∧
      cabling ℤ ![some 1, some 2, some 0] (gen ℤ (1 : Fin 3) 2 (by decide)) =
        gen ℤ (0 : Fin 3) 1 (by decide) := by
  rw [cabling_gen, cabling_gen]
  simp [Finset.sum_filter, Fin.sum_univ_succ, genFamily]

end Values

section General

variable (R : Type*) [CommRing R] {m n p : ℕ}

/-- Value. Deleting a strand sends the generators on it to zero. -/
theorem cabling_delete (s : Fin n → Option (Fin m)) (i j : Fin m) (h : i ≠ j)
    (hi : ∀ k, s k ≠ some i) : cabling R s (gen R i j h) = 0 := by
  rw [cabling_gen]
  simp [hi]

/-- Property. If the strands are placed by an injective map, the generators are moved by it. This
covers the simplicial maps, which add strands, and the permutations. -/
theorem cabling_of_injective (φ : Fin m → Fin n) (s : Fin n → Option (Fin m))
    (hs : ∀ k i, s k = some i ↔ k = φ i) (i j : Fin m) (h : i ≠ j) (h' : φ i ≠ φ j) :
    cabling R s (gen R i j h) = gen R (φ i) (φ j) h' := by
  rw [cabling_gen]
  simp [hs, Finset.sum_filter, genFamily_of_ne R h']

/-- Property. Cabling along the identity is the identity. -/
theorem cabling_id : cabling R (some : Fin n → Option (Fin n)) = LieHom.id :=
  lieHom_ext R fun i j h => cabling_of_injective R id some (by simp) i j h h

/-- A sum over the strands over `i` for the composite of two partial maps. -/
theorem sum_over_bind {M : Type*} [AddCommMonoid M] (s : Fin n → Option (Fin m))
    (s' : Fin p → Option (Fin n)) (i : Fin m) (f : Fin p → M) :
    ∑ a with (s' a).bind s = some i, f a =
      ∑ k with s k = some i, ∑ a with s' a = some k, f a := by
  simp_rw [Finset.sum_filter (fun a => s' a = _)]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  cases s' a with
  | none => simp
  | some k => simp [Finset.sum_ite_eq, Finset.mem_filter]

/-- Property. Cabling along `s` and then along `s'` is cabling along the composite partial map. -/
theorem cabling_comp (s : Fin n → Option (Fin m)) (s' : Fin p → Option (Fin n)) :
    (cabling R s').comp (cabling R s) = cabling R fun k => (s' k).bind s := by
  refine lieHom_ext R fun i j h => ?_
  rw [LieHom.comp_apply, cabling_gen, cabling_gen, map_sum, sum_over_bind]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp_rw [sum_over_bind s s' j]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
  rw [genFamily_of_ne R (ne_of_over h hk hl), cabling_gen]

end General

section Derivations

variable {K : Type*} [Field K] {m n : ℕ}

/-- Agreement. Under the map that sends the generators `t_kl` to the tangential derivations
`t^{k,l}`, the cabling maps are the simplicial and coproduct maps of tangential derivations. -/
theorem map_cabling_gen (s : Fin n → Option (Fin m))
    (ψ : DrinfeldKohnoLieAlgebra K n →ₗ[K] Fin n → KV.Ass K (Fin n))
    (hψ : ∀ k l h, ψ (gen K k l h) = KV.infBraid K n k l) (i j : Fin m) (h : i ≠ j) :
    ψ (cabling K s (gen K i j h)) = KV.ins s (KV.infBraid K m i j) := by
  rw [cabling_gen, map_sum]
  have h1 : ∀ k ∈ Finset.univ.filter fun k => s k = some i,
      ψ (∑ l with s l = some j, genFamily K k l) = ∑ l with s l = some j, KV.infBraid K n k l := by
    intro k hk
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    rw [genFamily_of_ne K (ne_of_over h hk hl), hψ]
  rw [Finset.sum_congr rfl h1]
  have hsubst (q : Fin m) : KV.Ass.subst (K := K) (fun q => ∑ a with s a = some q, KV.Ass.gen a)
      (KV.Ass.gen q) = ∑ a with s a = some q, KV.Ass.gen a :=
    KV.Ass.subst_gen_of_coeff_nil (by simp [KV.Ass.coeff_gen])
  funext a
  simp only [Finset.sum_apply, KV.infBraid, KV.ins]
  have hne {k : Fin n} {q : Fin m} (hk : s k = some q) (ha : s a ≠ some q) : a ≠ k := by
    rintro rfl
    exact ha hk
  by_cases hi : s a = some i
  · have hj : s a ≠ some j := fun e => h (Option.some_injective _ (hi.symm.trans e))
    rw [hi, Option.elim_some, if_pos rfl, hsubst,
      Finset.sum_eq_single_of_mem a (by simpa using hi) fun k hk hka => ?_]
    · simp
    · refine Finset.sum_eq_zero fun l hl => ?_
      rw [if_neg hka.symm, if_neg (hne (by simpa using hl) hj)]
  by_cases hj : s a = some j
  · rw [hj, Option.elim_some, if_neg h.symm, if_pos rfl, hsubst]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single_of_mem a (by simpa using hj) fun l hl hla => ?_]
    · rw [if_neg (hne (by simpa using hk) hi), if_pos rfl]
    · rw [if_neg (hne (by simpa using hk) hi), if_neg hla.symm]
  · rw [Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => by
      rw [if_neg (hne (by simpa using hk) hi), if_neg (hne (by simpa using hl) hj)]]
    cases ha : s a with
    | none => rfl
    | some q =>
      rw [Option.elim_some, if_neg (by rintro rfl; exact hi ha),
        if_neg (by rintro rfl; exact hj ha), map_zero]

end Derivations

section ChordDiagrams

open StrandChord StrandChord.ChordAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (R : Type*) [CommRing R]

/-- Agreement. The generators `t_kl` go to the chord diagrams with one chord under a homomorphism
into the algebra of chord diagrams on `n` strands, and it carries the cabling maps of infinitesimal
braids to the cabling maps of chord diagrams. -/
theorem exists_lieHom_chordAlgebra :
    ∃ φ : ∀ n, DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ ChordAlgebra R (Fin n),
      (∀ n i j h, φ n (gen R i j h) = of R (Fin n) (Diagram.chord i j)) ∧
      ∀ (m n : ℕ) (s : Fin n → Option (Fin m)) (x : DrinfeldKohnoLieAlgebra R m),
        φ n (cabling R s x) = pull R s (φ m x) := by
  have hex (n : ℕ) : ∃ φ : DrinfeldKohnoLieAlgebra R n →ₗ⁅R⁆ ChordAlgebra R (Fin n),
      ∀ i j h, φ (gen R i j h) = of R (Fin n) (Diagram.chord i j) := by
    refine exists_lieHom R (fun i j => of R (Fin n) (Diagram.chord i j))
      (fun i j h => by rw [Diagram.chord_comm h]) (fun i j l m hij hlm hil him hjl hjm => ?_)
      fun i j l hij hil hjl => ?_
    · rw [LieRing.of_associative_ring_bracket, of_chord_mul_comm hij hlm hil him hjl hjm, sub_self]
    · rw [LieRing.of_associative_ring_bracket, of_chord_mul_add hij hil hjl, sub_self]
  choose φ hφ using hex
  refine ⟨φ, hφ, fun m n s x => ?_⟩
  have h : (φ n).comp (cabling R s) = (pull R s).toLieHom.comp (φ m) := by
    refine lieHom_ext R fun i j h => ?_
    rw [LieHom.comp_apply, LieHom.comp_apply, hφ, cabling_gen, map_sum]
    refine Eq.trans ?_ (pull_of_chord R s h).symm
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
    rw [genFamily_of_ne R (ne_of_over h hk hl), hφ]
  exact LieHom.congr_fun h x

end ChordDiagrams

end Published.InfinitesimalBraid.CablingSanity
